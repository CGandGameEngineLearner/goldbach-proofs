import Conjectures.TriangleLogSaving.Gw06.Readings

open GW Finset
set_option maxHeartbeats 400000 in

theorem Conjectures.TriangleLogSaving.Gw06 : (open scoped Classical in
let shift := fun (P : Finset ℕ) (t : ℕ) => P.image (fun x => x+t)
let count := fun (X S : Finset ℕ) (d : ℤ) =>
    ((X ×ˢ S).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card
let R := fun (S : Finset ℕ) (d : ℕ) => (S.filter fun x => x+d ∈ S).card
∀ P W : Finset ℕ, ∀ s : ℕ, 0 < s → P.Nonempty → W.Nonempty →
 Disjoint P W → Disjoint (shift P s) W →
 let same := ∀ d : ℕ, 0 < d → R (shift P s ∪ W) d = R (P ∪ W) d
 (same ↔ ∀ d : ℤ, count P W d = count P W ((s:ℤ)-d)) ∧
 (same → (∀ p ∈ P, ∀ w ∈ W, ∃ q ∈ P, ∃ v ∈ W, w+v=p+q+s) ∧
   (∀ a b c e : ℕ, a ∈ P → b ∈ P → P ⊆ Finset.Icc a b →
      c ∈ W → e ∈ W → W ⊆ Finset.Icc c e → c+e=a+b+s))) := by
  classical
  intro shift count read P W s hs hp hw h h' same
  change Disjoint (sh P s) W at h'
  have aux (d : ℕ) : R (sh P s ∪ W) d = R (P ∪ W) d ↔
      C P W ((d:ℤ)+s) + C P W (-(d:ℤ)+s) = C P W d + C P W (-(d:ℤ)) := by
    rw [splitR _ _ h', splitR _ _ h, rshift, cshift, cshift]
    omega
  have main : same ↔ ∀ d : ℤ, C P W d = C P W ((s:ℤ)-d) := by
    constructor
    · intro H
      have eqn (d : ℕ) :
          C P W ((d:ℤ)+s) + C P W (-(d:ℤ)+s) = C P W d + C P W (-(d:ℤ)) := by
        apply (aux d).mp
        by_cases hd : 0 < d
        · exact H d hd
        have hd0 : d = 0 := by omega
        have hc : (sh P s).card = P.card :=
          card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)
        rw [hd0]
        simp only [R, Nat.add_zero, Finset.filter_mem_eq_inter,Finset.inter_self]
        rw [card_union_of_disjoint h',card_union_of_disjoint h,hc]
      have recu (d : ℤ) :
          C P W (d+s) + C P W ((s:ℤ)-d) = C P W d + C P W (-d) := by
        by_cases hd : 0 ≤ d
        · have t := eqn d.toNat
          rw [Int.toNat_of_nonneg hd, show -d+(s:ℤ) = (s:ℤ)-d by omega] at t
          exact t
        · have t := eqn (-d).toNat
          rw [Int.toNat_of_nonneg (by omega : 0 ≤ -d), neg_neg,
            show -d+(s:ℤ) = (s:ℤ)-d by omega] at t
          omega
      intro d
      let N := P.max' hp + W.max' hw + s
      suffices step : ∀ k : ℕ, ∀ a : ℤ, (N:ℤ) < a + k →
          C P W a = C P W ((s:ℤ)-a) by
        exact step ((N:ℤ)-d+1).toNat d (by omega)
      intro k
      induction k with
      | zero =>
        intro a ha
        have z (t : ℤ) (ht : W.max' hw < t ∨ t < -(P.max' hp : ℤ)) : C P W t = 0 := by
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          rintro ⟨x,y⟩ hxy
          simp only [mem_filter,mem_product] at hxy
          have hx := le_max' P x hxy.1.1
          have hy := le_max' W y hxy.1.2
          omega
        dsimp [N] at ha
        exact (z a (by omega)).trans (z _ (by omega)).symm
      | succ k ih =>
        intro a ha
        have t := ih (a+s) (by omega)
        rw [show (s:ℤ)-(a+s) = -a by omega] at t
        have t' := recu a
        omega
    · intro H d _
      apply (aux d).mpr
      have h1 := H ((d:ℤ)+s)
      have h2 := H (-(d:ℤ)+s)
      rw [show (s:ℤ)-((d:ℤ)+s) = -(d:ℤ) by omega] at h1
      rw [show (s:ℤ)-(-(d:ℤ)+s) = (d:ℤ) by omega] at h2
      omega
  refine ⟨main, ?_⟩
  intro H
  have pairs (p : ℕ) (hp : p ∈ P) (w : ℕ) (hw : w ∈ W) :
      ∃ q ∈ P, ∃ v ∈ W, w+v=p+q+s := by
    have pos : 0 < C P W ((w:ℤ)-p) :=
      card_pos.mpr ⟨(p,w), mem_filter.mpr ⟨mem_product.mpr ⟨hp,hw⟩,rfl⟩⟩
    rw [main.mp H _] at pos
    obtain ⟨⟨q,v⟩,hqv⟩ := card_pos.mp pos
    simp only [mem_filter,mem_product] at hqv
    exact ⟨q,hqv.1.1,v,hqv.1.2,by omega⟩
  refine ⟨pairs, ?_⟩
  intro a b c e ha hb hP hc he hW
  obtain ⟨q,hq,v,hv,h1⟩ := pairs b hb c hc
  obtain ⟨r,hr,u,hu,h2⟩ := pairs a ha e he
  have hq' := mem_Icc.mp (hP hq)
  have hr' := mem_Icc.mp (hP hr)
  have hv' := mem_Icc.mp (hW hv)
  have hu' := mem_Icc.mp (hW hu)
  omega
