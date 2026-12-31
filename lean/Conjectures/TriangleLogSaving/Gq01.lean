import Mathlib

namespace GQ1
open scoped Classical

noncomputable def extW (E : Finset ℕ) (w : ℕ → ℝ) (z : ℤ) : ℝ :=
  if ∃ x ∈ E, z = (x:ℤ) then w z.toNat else 0

def Sym (P : Finset ℕ) (s : ℕ) (W : ℤ → ℝ) :=
  ∀ d : ℤ, (∑ p ∈ P, W ((p:ℤ)+d)) = ∑ p ∈ P, W ((p:ℤ)+((s:ℤ)-d))

end GQ1

namespace GQ1
open scoped Classical

theorem extWsum (E : Finset ℕ) (w : ℕ → ℝ) (z : ℤ) :
    extW E w z = ∑ x ∈ E, if z = (x:ℤ) then w x else 0 := by
  unfold extW
  split_ifs with h
  · obtain ⟨x,hx,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx (fun y _ hy =>
      ite_eq_right (by omega : (x:ℤ) ≠ (y:ℤ)))]
    simp
  · exact (Finset.sum_eq_zero (fun x hx => ite_eq_right (fun he => h ⟨x,hx,he⟩))).symm

private theorem sumAbs (E P : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} (hd : 0 < d) :
    (∑ x ∈ E, ((P.filter fun p => Nat.dist p x = d).card:ℝ) * w x) =
    (∑ p ∈ P, extW E w ((p:ℤ)+d)) + (∑ p ∈ P, extW E w ((p:ℤ)+(-(d:ℤ)))) := by
  simp only [extWsum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := P)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_boole, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold Nat.dist
  split_ifs <;> first | omega | simp

theorem balance {P Q E : Finset ℕ} {n s : ℕ} (hs : 0 < s)
    (hq : Q = P.image (fun x => x+s)) (hb : P ∪ Q ∪ E ⊆ Finset.Icc 0 n)
    (w : ℕ → ℝ) :
    (∀ d ∈ Finset.Icc 1 n, ∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
      ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x = 0) ↔ Sym P s (extW E w) := by
  subst Q
  let r (z : ℤ) := ∑ p ∈ P, extW E w ((p:ℤ) + z)
  have sh (z : ℤ) :
      ∑ q ∈ P.image (fun x => x+s), extW E w ((q:ℤ) + z) = r (s+z) := by
    rw [Finset.sum_image (fun _ _ _ _ eq => Nat.add_right_cancel eq)]
    simp only [r, Nat.cast_add, add_assoc]
  have expr (d : ℕ) (hd : 0 < d) :
      (∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
      (((P.image fun x => x+s).filter fun q => Nat.dist q x = d).card:ℝ)) * w x)
      = r d + r (-d) - (r (s + (d:ℤ)) + r (s - (d:ℤ))) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [sumAbs E P w hd, sumAbs E _ w hd, sh, sh, sub_eq_add_neg (s:ℤ)]
  constructor
  · intro hh
    have pos (d : ℕ) (hd : 0 < d) : r d = r (s-(d:ℤ)) := by
      suffices ∀ k : ℕ, ∀ j : ℕ, 0 < j → n < j+k → r j = r (s-(j:ℤ)) by
        exact this n d hd (by omega)
      intro k
      induction k with
      | zero =>
        intro j _ hj
        have zero (z : ℤ) (hz : ∀ p ∈ P, ∀ x ∈ E, (p:ℤ)+z ≠ (x:ℤ)) : r z = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          unfold extW
          exact ite_eq_right (fun ⟨x,hx,he⟩ => hz p hp x hx he)
        rw [zero j, zero (s-(j:ℤ))]
        · intro p hp x _
          have := (Finset.mem_Icc.mp (hb (Finset.mem_union_left _
            (Finset.mem_union_right P (Finset.mem_image_of_mem (fun x => x+s) hp))))).2
          omega
        · intro p _ x hx
          have := (Finset.mem_Icc.mp (hb (Finset.mem_union_right _ hx))).2
          omega
      | succ k ih =>
        intro j hj hle
        by_cases l : j ≤ n
        · have eq := hh j (Finset.mem_Icc.mpr ⟨hj,l⟩)
          rw [expr j hj] at eq
          have eq' := ih (s+j) (by omega) (by omega)
          rw [Nat.cast_add, show (s:ℤ) - (s + (j:ℤ)) = -(j:ℤ) by omega] at eq'
          linarith
        exact ih j hj (by omega)
    intro z
    change r z = r (s-z)
    by_cases hz : 0 < z
    · simpa [Int.toNat_of_nonneg (le_of_lt hz)] using pos z.toNat (by omega)
    have h : 0 < (s:ℤ)-z := by omega
    simpa [Int.toNat_of_nonneg (le_of_lt h)] using (pos ((s:ℤ)-z).toNat (by omega)).symm
  · intro hv d hd
    rw [expr d (Finset.mem_Icc.mp hd).1]
    change ∀ z : ℤ, r z = r (s-z) at hv
    rw [hv d, hv (-(d:ℤ)), sub_neg_eq_add, add_comm, sub_self]

end GQ1

namespace GQ1
open scoped Classical

theorem symConv (P : Finset ℕ) (s : ℕ) (D : Finset ℤ) (U : ℤ → ℝ)
    (hd : ∀ j ∈ D, (s:ℤ)-j ∈ D) (hu : ∀ j ∈ D, U j = U ((s:ℤ)-j)) :
    Sym P s (fun z => ∑ j ∈ D, if ∃ p ∈ P, z=(p:ℤ)+j then U j else 0) := by
  have iden (z j : ℤ) : (if ∃ p ∈ P, z=(p:ℤ)+j then U j else 0) =
      ∑ q ∈ P, if z=(q:ℤ)+j then U j else 0 := by
    split_ifs with h
    · obtain ⟨p,hp,rfl⟩ := h
      rw [Finset.sum_eq_single_of_mem p hp (fun q _ hq =>
        ite_eq_right (by omega : (p:ℤ)+j ≠ (q:ℤ)+j)), ite_eq_left rfl]
    · exact (Finset.sum_eq_zero (fun q hq => ite_eq_right (fun he => h ⟨q,hq,he⟩))).symm
  intro d
  simp only [iden]
  rw [Finset.sum_comm (s := P) (t := D), Finset.sum_comm (s := P) (t := D)]
  refine Finset.sum_bij (fun j _ => (s:ℤ)-j) hd (fun _ _ _ _ h => by omega)
    (fun j hj => ⟨(s:ℤ)-j, hd _ hj, sub_sub_cancel _ _⟩) ?_
  intro j hj
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [hu j hj]
  split_ifs <;> first | rfl | omega

end GQ1

namespace GQ1
open scoped Classical

theorem back (P E : Finset ℕ) (D : Finset ℤ) (s : ℕ)
    (hd : ∀ j ∈ D, (s:ℤ)-j ∈ D ∧ ∀ p ∈ P, ∃ x ∈ E, (x:ℤ) = (p:ℤ)+j)
    (w : ℕ → ℝ) (v : ℤ → ℝ) (hv : ∀ j ∈ D, 0 ≤ v j ∧ v j = v ((s:ℤ)-j))
    (he : ∀ x ∈ E, w x = ∑ j ∈ D, if ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j then v j else 0) :
    (∀ x ∈ E, 0 ≤ w x) ∧ Sym P s (extW E w) := by
  constructor
  · intro x hx
    rw [he x hx]
    refine Finset.sum_nonneg fun j hj => ?_
    split_ifs
    · exact (hv j hj).1
    · exact le_rfl
  · have val : extW E w = (fun z : ℤ =>
        ∑ j ∈ D, if ∃ p ∈ P, z = (p:ℤ)+j then v j else 0) := by
      funext z
      unfold extW
      split_ifs with hz
      · obtain ⟨x,hx,rfl⟩ := hz
        rw [Int.toNat_natCast]
        exact he x hx
      · symm
        refine Finset.sum_eq_zero fun j hj => ite_eq_right ?_
        rintro ⟨p,hp,hp'⟩
        obtain ⟨x,hx,hx'⟩ := (hd j hj).2 p hp
        exact hz ⟨x,hx,hp'.trans hx'.symm⟩
    rw [val]
    exact symConv P s D v (fun _ hj => (hd _ hj).1) (fun _ hj => (hv _ hj).2)

end GQ1

namespace GQ1
def Eqn (C : Finset ℕ) (a h s : ℕ) (W : ℤ → ℝ) : Prop :=
  ∀ z : ℤ, W z + W (z-h) + (∑ b ∈ C, W (z-h+((b:ℤ)-a))) =
    W ((h:ℤ)+s-z) + W (2*(h:ℤ)+s-z) + (∑ b ∈ C, W ((h:ℤ)+s-z+((b:ℤ)-a)))
end GQ1

namespace GQ1

theorem edgeSym {C : Finset ℕ} {a h s l : ℕ} {W : ℤ → ℝ}
    (hh : 0 < h) (hl : 25*l ≤ h)
    (hc : ∀ x ∈ C, 100*a+39*h ≤ 100*x ∧ 100*x ≤ 100*a+41*h)
    (he : Eqn C a h s W)
    (hz : ∀ z : ℤ, z < -(l:ℤ) ∨ (h:ℤ)+s+l < z → W z = 0)
    (t : ℤ) (ht : 10*t ≤ 3*(h:ℤ)) : W t = W ((h:ℤ)+s-t) := by
  have h1 : (∑ b ∈ C, W (t-h+((b:ℤ)-a))) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    have := hc b hb
    exact hz _ (.inl (by omega))
  have h2 : (∑ b ∈ C, W ((h:ℤ)+s-t+((b:ℤ)-a))) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    have := hc b hb
    exact hz _ (.inr (by omega))
  have eq := he t
  rw [h1, h2, hz (t-h) (.inl (by omega)), hz (2*(h:ℤ)+s-t) (.inr (by omega))] at eq
  simpa only [add_zero] using eq

theorem edgeZero {C : Finset ℕ} {D : Finset ℤ} {a h s l : ℕ} {W : ℤ → ℝ}
    (hh : 0 < h) (hl : 25*l ≤ h)
    (hc : ∀ x ∈ C, 100*a+39*h ≤ 100*x ∧ 100*x ≤ 100*a+41*h)
    (he : Eqn C a h s W)
    (hz : ∀ z : ℤ, z < -(l:ℤ) ∨ (h:ℤ)+s+l < z → W z = 0)
    (hn : ∀ z : ℤ, 0 ≤ W z)
    (hole : ∀ t : ℤ, -(l:ℤ) ≤ t → 10*t ≤ 3*(h:ℤ) → t ∉ D →
      ∃ c ∈ C, W ((c:ℤ)-a+t) = 0 ∧
       (∀ b ∈ C, ∀ j ∈ D, (c:ℤ)+t+b ≠ 2*(a:ℤ)+h+j))
    (y : ℤ) (hy : 10*y ≤ 3*(h:ℤ)) (hyo : y ∉ D) : W y = 0 := by
  classical
  by_contra hne
  let A := (Finset.Icc (-(l:ℤ)) (h:ℤ)).filter (fun t => 10*t ≤ 3*(h:ℤ) ∧ t ∉ D ∧ W t ≠ 0)
  have hyl : -(l:ℤ) ≤ y := le_of_not_gt fun h => hne (hz _ (.inl h))
  have ha : A.Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hyl, by omega⟩, hy, hyo, hne⟩⟩
  let t := A.min' ha
  obtain ⟨hb, ht, hto, hnt⟩ := Finset.mem_filter.mp (A.min'_mem ha)
  have htlo := (Finset.mem_Icc.mp hb).1
  obtain ⟨c,hcC,hct,hcb⟩ := hole t htlo ht hto
  have hbc := hc c hcC
  let z := (c:ℤ)-a+t
  have h1 : (∑ b ∈ C, W (z-h+((b:ℤ)-a))) = 0 := by
    apply Finset.sum_eq_zero
    intro b hbC
    have hbb := hc b hbC
    let j := z-h+((b:ℤ)-a)
    have hj : j ∉ D := fun hj => hcb b hbC j hj (by dsimp [j, z]; omega)
    by_contra hnj
    have jlo : -(l:ℤ) ≤ j := le_of_not_gt fun h => hnj (hz _ (.inl h))
    have hjt : j < t := by dsimp [j,z]; omega
    have hAj : j ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨jlo, by omega⟩, by omega, hj, hnj⟩
    exact not_lt_of_ge (A.min'_le j hAj) hjt
  have h2 : W (z-h) = 0 := hz _ (.inl (by dsimp [z]; omega))
  have h3 : W z = 0 := hct
  have eq := he z
  rw [h1, h2, h3] at eq
  have h4 := Finset.single_le_sum (f := fun b : ℕ => W ((h:ℤ)+s-z+((b:ℤ)-a)))
    (fun b _ => hn _) hcC
  rw [show (h:ℤ)+s-z+((c:ℤ)-a) = (h:ℤ)+s-t by dsimp [z]; omega,
    ← edgeSym hh hl hc he hz t ht] at h4
  apply hnt
  exact le_antisymm (by linarith only [h4, eq, hn ((h:ℤ)+s-z), hn (2*(h:ℤ)+s-z)]) (hn t)

end GQ1

namespace GQ1

theorem compareEdges {C : Finset ℕ} {D : Finset ℤ} {a h s l : ℕ} {W : ℤ → ℝ}
    (hh : 0 < h) (hs : 25*s ≤ h) (hl : 25*l ≤ h)
    (hc : ∀ x ∈ C, 100*a+39*h ≤ 100*x ∧ 100*x ≤ 100*a+41*h)
    (hd : ∀ j ∈ D, 0 < j ∧ j < (s:ℤ))
    (he : Eqn C a h s W)
    (hz : ∀ z : ℤ, z < -(l:ℤ) ∨ (h:ℤ)+s+l < z → W z = 0)
    (ho : ∀ y : ℤ, 10*y ≤ 3*(h:ℤ) → y ∉ D → W y = 0)
    (c : ℕ) (hcC : c ∈ C) (j : ℤ) (hj : j ∈ D) :
    (∑ b ∈ C, W ((c:ℤ)+j-b)) = ∑ b ∈ C, W ((s:ℤ)-((c:ℤ)+j-b)) := by
  let z := (c:ℤ)-a+j
  have hbc := hc c hcC
  have hb := hd j hj
  have zl : 100*z ≥ 39*(h:ℤ) := by dsimp [z]; omega
  have zu : 100*z ≤ 41*(h:ℤ)+100*(s:ℤ) := by dsimp [z]; omega
  have h1 : (∑ b ∈ C, W (z-h+((b:ℤ)-a))) = 0 := by
    apply Finset.sum_eq_zero
    intro b hbC
    have := hc b hbC
    exact hz _ (.inl (by omega))
  have h2 : (∑ b ∈ C, W ((h:ℤ)+s-z+((b:ℤ)-a))) =
      ∑ b ∈ C, W ((c:ℤ)+j-b) := by
    apply Finset.sum_congr rfl
    intro b hbC
    have := hc b hbC
    rw [edgeSym hh hl hc he hz ((c:ℤ)+j-b) (by omega)]
    congr 1
    dsimp [z]
    omega
  have e1 := he z
  rw [h1, h2, hz (z-h) (.inl (by omega)), hz (2*(h:ℤ)+s-z) (.inr (by omega))] at e1
  have h3 : (∑ b ∈ C, W (z+h-h+((b:ℤ)-a))) = 0 := by
    apply Finset.sum_eq_zero
    intro b hbC
    have := hc b hbC
    let y := (h:ℤ)+s-(z+h-h+((b:ℤ)-a))
    have yy : 10*y ≤ 3*(h:ℤ) := by dsimp [y]; omega
    have hy : y ∉ D := by
      intro hy
      have hy' := hd y hy
      dsimp [y] at hy'
      omega
    have hsym := edgeSym hh hl hc he hz y yy
    rw [show (h:ℤ)+s-y = z+h-h+((b:ℤ)-a) by dsimp [y]; omega] at hsym
    exact hsym.symm.trans (ho y yy hy)
  have h4 : (∑ b ∈ C, W ((h:ℤ)+s-(z+h)+((b:ℤ)-a))) =
      ∑ b ∈ C, W ((s:ℤ)-((c:ℤ)+j-b)) := by
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    dsimp [z]
    omega
  have e2 := he (z+h)
  rw [h3, h4, hz (z+h) (.inr (by omega)), hz ((h:ℤ)+s-(z+h)) (.inl (by omega)),
    show 2*(h:ℤ)+s-(z+h) = (h:ℤ)+s-z by omega, add_sub_cancel_right] at e2
  linarith only [e1, e2]

theorem dSym {C : Finset ℕ} {D : Finset ℤ} {a h s : ℕ} {W : ℤ → ℝ}
    (hs : 25*s ≤ h) (hn : C.Nonempty)
    (hc : ∀ x ∈ C, 100*a+39*h ≤ 100*x ∧ 100*x ≤ 100*a+41*h)
    (hd : ∀ j ∈ D, 0 < j ∧ j < (s:ℤ) ∧ (s:ℤ)-j ∈ D)
    (ho : ∀ y : ℤ, 10*y ≤ 3*(h:ℤ) → y ∉ D → W y = 0)
    (he : ∀ c ∈ C, ∀ j ∈ D,
      (∑ b ∈ C, W ((c:ℤ)+j-b)) = ∑ b ∈ C, W ((s:ℤ)-((c:ℤ)+j-b))) :
    ∀ i ∈ D, W i = W ((s:ℤ)-i) := by
  classical
  intro i hi
  by_contra hnw
  let A := D.filter (fun j => W j ≠ W ((s:ℤ)-j))
  have ha : A.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hnw⟩⟩
  let j := A.min' ha
  have hjA : j ∈ A := A.min'_mem ha
  obtain ⟨hj, hjn⟩ := Finset.mem_filter.mp hjA
  have hb := hd j hj
  let c := C.min' hn
  have hcC : c ∈ C := C.min'_mem hn
  have hbc := hc c hcC
  have e := sub_eq_zero.mpr (he c hcC j hj)
  rw [← Finset.sum_sub_distrib] at e
  rw [Finset.sum_eq_single_of_mem c hcC] at e
  · rw [show (c:ℤ)+j-c = j by omega] at e
    exact hjn (sub_eq_zero.mp e)
  intro b hbC hne
  have hbb := hc b hbC
  have hcb : c ≤ b := C.min'_le b hbC
  let t := (c:ℤ)+j-b
  have ht : t < j := by dsimp [t]; omega
  apply sub_eq_zero.mpr
  change W t = W ((s:ℤ)-t)
  by_cases htD : t ∈ D
  · by_contra hnt
    have htA : t ∈ A := Finset.mem_filter.mpr ⟨htD, hnt⟩
    exact not_lt_of_ge (A.min'_le t htA) ht
  have htt : (s:ℤ)-t ∉ D := by
    intro h'
    have h'' := (hd _ h').2.2
    rw [sub_sub_cancel] at h''
    exact htD h''
  rw [ho t (by omega) htD, ho ((s:ℤ)-t) (by dsimp [t]; omega) htt]

end GQ1

namespace GQ1
open scoped Classical

theorem middleZero {C : Finset ℕ} {a h s : ℕ} {R : ℤ → ℝ} (hh : 0 < h) (hs : 25*s ≤ h)
    (hn : C.Nonempty) (hc : ∀ x ∈ C, 100*a+39*h ≤ 100*x ∧ 100*x ≤ 100*a+41*h)
    (he : Eqn C a h s R)
    (hz : ∀ z : ℤ, 10*z ≤ 3*(h:ℤ) ∨ 10*((h:ℤ)+s-z) ≤ 3*(h:ℤ) → R z = 0) :
    ∀ z, R z = 0 := by
  have half (z : ℤ) (hl : 2*z ≤ (h:ℤ)+s) : R z = R ((h:ℤ)+s-z) := by
    have H := he z
    have l : (∑ b ∈ C, R (z-h+((b:ℤ)-a))) = 0 := by
      refine Finset.sum_eq_zero fun b hb => hz _ ?_
      have := hc b hb
      omega
    have r : (∑ b ∈ C, R ((h:ℤ)+s-z+((b:ℤ)-a))) = 0 := by
      refine Finset.sum_eq_zero fun b hb => hz _ ?_
      have := hc b hb
      omega
    rw [l, r, hz (z-h) (by omega), hz (2*(h:ℤ)+s-z) (by omega)] at H
    simpa only [add_zero] using H
  have symmR (z : ℤ) : R z = R ((h:ℤ)+s-z) := by
    by_cases hle : 2*z ≤ (h:ℤ)+s
    · exact half z hle
    simpa only [sub_sub_cancel] using (half ((h:ℤ)+s-z) (by omega)).symm
  intro z
  by_contra hne
  let T := (Finset.Icc (0:ℤ) ((h:ℤ)+s)).filter (fun x => R x ≠ 0)
  have mem (x : ℤ) (hx : R x ≠ 0) : x ∈ T := by
    have := mt (hz x) hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hx⟩
  have nt : T.Nonempty := ⟨z,mem z hne⟩
  let t := T.min' nt
  let c := C.min' hn
  have hc' : c ∈ C := C.min'_mem _
  have htc : R t ≠ 0 := (Finset.mem_filter.mp (T.min'_mem _)).2
  have smaller (x : ℤ) (hx : x < t) : R x = 0 := by
    by_contra hne'
    exact hx.not_ge (T.min'_le _ (mem x hne'))
  let u := t+((c:ℤ)-a)
  have l : (∑ b ∈ C, R (u-h+((b:ℤ)-a))) = 0 := by
    refine Finset.sum_eq_zero fun b hb => smaller _ ?_
    have := hc b hb
    have := hc c hc'
    unfold u
    omega
  have r : (∑ b ∈ C, R ((h:ℤ)+s-u+((b:ℤ)-a))) = R t := by
    rw [Finset.sum_eq_single_of_mem c hc']
    · rw [symmR]
      congr 1
      unfold u
      omega
    intro b hb hb'
    rw [symmR]
    apply smaller
    have : c ≤ b := C.min'_le _ hb
    unfold u
    omega
  have H := he u
  rw [l,r,symmR u,symmR (u-h),show (h:ℤ)+s-(u-h) = 2*(h:ℤ)+s-u by omega] at H
  exact htc (by linarith)

end GQ1

namespace GQ1
open scoped Classical

theorem symEqn {C : Finset ℕ} {a h s : ℕ} {W : ℤ → ℝ}
    (hh : 0 < h)
    (hc : ∀ x ∈ C, 100*a+39*h ≤ 100*x ∧ 100*x ≤ 100*a+41*h)
    (hw : Sym (insert a (insert (a+h) C)) s W) :
    Eqn C a h s (fun z => W ((a:ℤ)+z)) := by
  have ha : a ∉ insert (a+h) C := by
    intro ha
    rcases Finset.mem_insert.mp ha with h'|h'
    · omega
    · have := hc _ h'
      omega
  have hah : a+h ∉ C := by
    intro h'
    have := hc _ h'
    omega
  intro z
  have eq := hw (z-h)
  rw [Finset.sum_insert ha, Finset.sum_insert hah, Finset.sum_insert ha,
    Finset.sum_insert hah] at eq
  have h₁ (b : ℕ) : (a:ℤ)+(z-h+((b:ℤ)-a)) = (b:ℤ)+(z-h) := by omega
  have h₂ (b : ℕ) : (a:ℤ)+((h:ℤ)+s-z+((b:ℤ)-a)) = (b:ℤ)+((s:ℤ)-(z-h)) := by omega
  simp only [h₁, h₂]
  rw [show ((a+h:ℕ):ℤ)+(z-h) = a+z by omega,
    show ((a+h:ℕ):ℤ)+((s:ℤ)-(z-h)) = (a:ℤ)+(2*(h:ℤ)+s-z) by omega,
    show (a:ℤ)+((s:ℤ)-(z-h)) = (a:ℤ)+((h:ℤ)+s-z) by omega] at eq
  linarith only [eq]

theorem eqnSub {C : Finset ℕ} {a h s : ℕ} {U V : ℤ → ℝ}
    (hu : Eqn C a h s U) (hv : Eqn C a h s V) :
    Eqn C a h s (fun z => U z - V z) := by
  intro z
  simp only [Finset.sum_sub_distrib]
  linarith only [hu z, hv z]

theorem marginEq {C : Finset ℕ} {D : Finset ℤ} {a h s : ℕ} {W : ℤ → ℝ}
    (hh : 0 < h) (_hs : 25*s ≤ h)
    (hc : ∀ x ∈ C, 100*a+39*h ≤ 100*x ∧ 100*x ≤ 100*a+41*h)
    (hd : ∀ j ∈ D, 0 < j ∧ j < (s:ℤ) ∧ (s:ℤ)-j ∈ D)
    (ho : ∀ y : ℤ, 10*y ≤ 3*(h:ℤ) → y ∉ D → W y = 0)
    (he : ∀ t : ℤ, 10*t ≤ 3*(h:ℤ) → W t = W ((h:ℤ)+s-t))
    (hu : ∀ j ∈ D, W j = W ((s:ℤ)-j))
    (z : ℤ) (hz : 10*z ≤ 3*(h:ℤ) ∨ 10*((h:ℤ)+s-z) ≤ 3*(h:ℤ)) :
    W z = ∑ j ∈ D, if ∃ p ∈ insert a (insert (a+h) C), (a:ℤ)+z=(p:ℤ)+j then W j else 0 := by
  let P := insert a (insert (a+h) C)
  have aux : ∃ i : ℤ, (∀ j ∈ D, (∃ p ∈ P, (a:ℤ)+z=(p:ℤ)+j) ↔ j = i) ∧
      (i ∈ D → W z = W i) ∧ (i ∉ D → W z = 0) := by
    rcases hz with hz|hz
    · refine ⟨z, ?_, fun _ => rfl, ho z hz⟩
      intro j hj
      have hbj := hd j hj
      refine ⟨?_, fun e => ⟨a, Finset.mem_insert_self _ _, by omega⟩⟩
      rintro ⟨p,hp,ep⟩
      simp only [P, Finset.mem_insert] at hp
      rcases hp with hp | hp | hp
      · omega
      · omega
      · have := hc p hp
        omega
    · have hwe := he _ hz
      rw [sub_sub_cancel] at hwe
      refine ⟨z-h, ?_, ?_, ?_⟩
      · intro j hj
        have hbj := hd j hj
        refine ⟨?_, fun e => ⟨a+h, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by omega⟩⟩
        rintro ⟨p,hp,ep⟩
        simp only [P, Finset.mem_insert] at hp
        rcases hp with hp | hp | hp
        · omega
        · omega
        · have := hc p hp
          omega
      · intro hi
        rw [hu _ hi, show (s:ℤ)-(z-h) = (h:ℤ)+s-z by omega, hwe]
      · intro hi
        rw [← hwe]
        apply ho _ hz
        intro hj
        have hb := (hd _ hj).2.2
        rw [show (s:ℤ)-((h:ℤ)+s-z)=z-h by omega] at hb
        exact hi hb
  obtain ⟨i,hi,hei,hzi⟩ := aux
  by_cases hiD : i ∈ D
  · rw [Finset.sum_eq_single_of_mem i hiD]
    · rw [ite_eq_left ((hi _ hiD).mpr rfl), hei hiD]
    intro j hj hne
    exact ite_eq_right (fun e => hne ((hi _ hj).mp e))
  rw [hzi hiD]
  symm
  apply Finset.sum_eq_zero
  intro j hj
  exact ite_eq_right (fun e => hiD (((hi _ hj).mp e) ▸ hj))

end GQ1

namespace GQ1
open scoped Classical

theorem forward : (open scoped Classical in
∀ n a h s l : ℕ, 0 < h → 0 < s → 25*s ≤ h → 25*l ≤ h →
∀ C E : Finset ℕ, ∀ D : Finset ℤ,
 (∀ x ∈ C, 100*a+39*h ≤ 100*x ∧ 100*x ≤ 100*a+41*h) →
let P := insert a (insert (a+h) C)
let Q := P.image fun x => x+s
P ∪ Q ∪ E ⊆ Finset.Icc 0 n → Disjoint P Q → Disjoint (P ∪ Q) E →
 (∀ x ∈ E, a ≤ x+l ∧ x ≤ a+h+s+l) →
 (∀ j ∈ D, 0 < j ∧ j < (s:ℤ) ∧ (s:ℤ)-j ∈ D ∧
    ∀ p ∈ P, ∃ x ∈ E, (x:ℤ) = (p:ℤ)+j) →
 (∀ t : ℤ, -(l:ℤ) ≤ t → 10*t ≤ 3*(h:ℤ) → t ∉ D →
   ∃ c ∈ C, (∀ y ∈ E, (c:ℤ)+t ≠ (y:ℤ)) ∧
    (∀ b ∈ C, ∀ j ∈ D, (c:ℤ)+t+b ≠ 2*(a:ℤ)+h+j)) →
let tr := fun (x : ℕ) (j : ℤ) => ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j
let repr := fun (C : Finset ℤ) (v : ℤ → ℝ) (x : ℕ) =>
 ∑ j ∈ C, if tr x j then v j else 0
∀ w : ℕ → ℝ,
 (∀ x ∈ E, 0 ≤ w x) → Sym P s (extW E w) →
 ∃ v : ℤ → ℝ, (∀ j ∈ D, 0 ≤ v j ∧ v j = v ((s:ℤ)-j)) ∧
    ∀ x ∈ E, w x = repr D v x) := by
  intro n a h s l hh _ hs hl C E D hc P Q _ _ _ hE hD hole tr repr w hn hsym
  let W := fun t : ℤ => extW E w ((a:ℤ)+t)
  have hw : Eqn C a h s W := symEqn hh hc hsym
  have hnn : ∀ z : ℤ, 0 ≤ W z := by
    intro z
    dsimp only [W,extW]
    split_ifs with hx
    · obtain ⟨x,hx,he⟩ := hx
      rw [he, Int.toNat_natCast]
      exact hn x hx
    · exact le_rfl
  have hzero : ∀ z : ℤ, z < -(l:ℤ) ∨ (h:ℤ)+s+l < z → W z = 0 := by
    intro z hz
    dsimp only [W,extW]
    apply ite_eq_right
    rintro ⟨x,hx,he⟩
    have := hE _ hx
    omega
  have hholes : ∀ t : ℤ, -(l:ℤ) ≤ t → 10*t ≤ 3*(h:ℤ) → t ∉ D →
      ∃ c ∈ C, W ((c:ℤ)-a+t) = 0 ∧
       (∀ b ∈ C, ∀ j ∈ D, (c:ℤ)+t+b ≠ 2*(a:ℤ)+h+j) := by
    intro t ht ht' htD
    obtain ⟨c,hcC,hct,hcb⟩ := hole t ht ht' htD
    refine ⟨c, hcC, ?_, hcb⟩
    dsimp only [W,extW]
    apply ite_eq_right
    rintro ⟨y,hy,he⟩
    exact hct y hy (by omega)
  have hcn : C.Nonempty := by
    have h0 : (0:ℤ) ∉ D := fun hj => (lt_irrefl _) (hD 0 hj).1
    obtain ⟨c,hcC,_⟩ := hole 0 (by omega) (by omega) h0
    exact ⟨c,hcC⟩
  have hd : ∀ j ∈ D, 0 < j ∧ j < (s:ℤ) ∧ (s:ℤ)-j ∈ D :=
    fun j hj => ⟨(hD j hj).1,(hD j hj).2.1,(hD j hj).2.2.1⟩
  have hdo : ∀ j ∈ D, 0 < j ∧ j < (s:ℤ) := fun j hj => ⟨(hd j hj).1,(hd j hj).2.1⟩
  have he := edgeSym hh hl hc hw hzero
  have ho := edgeZero hh hl hc hw hzero hnn hholes
  have hu := dSym hs hcn hc hd ho (compareEdges hh hs hl hc hdo hw hzero ho)
  have hv := symEqn hh hc (symConv P s D W (fun j hj => (hd j hj).2.2) hu)
  have htot := middleZero hh hs hcn hc (eqnSub hw hv)
    (fun z hz => sub_eq_zero.mpr (marginEq hh hs hc hd ho he hu z hz))
  refine ⟨W, fun j hj => ⟨hnn j, hu j hj⟩, ?_⟩
  intro x hx
  have ex := sub_eq_zero.mp (htot ((x:ℤ)-a))
  dsimp only [W] at ex
  rw [add_sub_cancel, extW, ite_eq_left (show ∃ y ∈ E, (x:ℤ)=(y:ℤ) from ⟨x,hx,rfl⟩),
    Int.toNat_natCast] at ex
  exact ex

end GQ1

theorem Conjectures.TriangleLogSaving.Gq01 : (open scoped Classical in
∀ n a h s l : ℕ, 0 < h → 0 < s → 25*s ≤ h → 25*l ≤ h →
∀ C E : Finset ℕ, ∀ D : Finset ℤ,
 (∀ x ∈ C, 100*a+39*h ≤ 100*x ∧ 100*x ≤ 100*a+41*h) →
let P := insert a (insert (a+h) C)
let Q := P.image fun x => x+s
P ∪ Q ∪ E ⊆ Finset.Icc 0 n → Disjoint P Q → Disjoint (P ∪ Q) E →
 (∀ x ∈ E, a ≤ x+l ∧ x ≤ a+h+s+l) →
 (∀ j ∈ D, 0 < j ∧ j < (s:ℤ) ∧ (s:ℤ)-j ∈ D ∧
    ∀ p ∈ P, ∃ x ∈ E, (x:ℤ) = (p:ℤ)+j) →
 (∀ t : ℤ, -(l:ℤ) ≤ t → 10*t ≤ 3*(h:ℤ) → t ∉ D →
   ∃ c ∈ C, (∀ y ∈ E, (c:ℤ)+t ≠ (y:ℤ)) ∧
    (∀ b ∈ C, ∀ j ∈ D, (c:ℤ)+t+b ≠ 2*(a:ℤ)+h+j)) →
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let tr := fun (x : ℕ) (j : ℤ) => ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j
let repr := fun (C : Finset ℤ) (v : ℤ → ℝ) (x : ℕ) =>
 ∑ j ∈ C, if tr x j then v j else 0
∀ w : ℕ → ℝ,
 ((∀ x ∈ E, 0 ≤ w x) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)) ↔
 ∃ v : ℤ → ℝ, (∀ j ∈ D, 0 ≤ v j ∧ v j = v ((s:ℤ)-j)) ∧
    ∀ x ∈ E, w x = repr D v x) := by
  classical
  intro n a h s l hh hs hs25 hl25 C E D hc P Q hsub hpq hdis hE hD hole M J tr repr w
  have hbal : (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) ↔ GQ1.Sym P s (GQ1.extW E w) :=
    GQ1.balance hs rfl hsub w
  rw [hbal]
  constructor
  · rintro ⟨hn,hsym⟩
    exact GQ1.forward n a h s l hh hs hs25 hl25 C E D hc hsub hpq hdis hE hD hole w hn hsym
  · rintro ⟨v,hv,he⟩
    exact GQ1.back P E D s (fun j hj => (hD j hj).2.2) w v hv he
