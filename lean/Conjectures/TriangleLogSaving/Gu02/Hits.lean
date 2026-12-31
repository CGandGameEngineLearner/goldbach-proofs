import Conjectures.TriangleLogSaving.Gu02.Fees

open Finset
open scoped Classical
noncomputable section
namespace ShiftR

variable {m b : ℕ} {P Q Z U X : Finset ℕ}

private theorem submod {x : ℕ} (h : m ≤ x) : (x-m) % m = x % m := by
  exact (Nat.add_mod_right (x-m) m).symm.trans (by rw [Nat.sub_add_cancel h])

private theorem joinInj {S T : Finset ℕ} (hs : inj m S) (ht : inj m T)
    (hn : ∀ x ∈ S, ∀ y ∈ T, x % m ≠ y % m) :
    inj m (S ∪ T) ∧ Disjoint S T := by
  refine ⟨?_, disjoint_left.mpr fun x hx hy => hn x hx x hy rfl⟩
  intro x hx y hy he
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact hs x hx y hy he
  · exact (hn x hx y hy he).elim
  · exact (hn y hy x hx he.symm).elim
  · exact ht x hx y hy he

private theorem blocks (b : ℕ) (ha : batch m P Q Z U X) :
    inj m (A m b P Q Z U) ∧ (A m b P Q Z U).card = P.card + Q.card + Z.card + U.card ∧
    Disjoint (leftS m P) (rightS m Q) ∧ (leftS m P).card = P.card ∧
    (rightS m Q).card = Q.card ∧ (onS m b Z).card = Z.card := by
  obtain ⟨s,l,p,q,z,d,a,u⟩ := ha
  have s0 (x) (hx : x ∈ X) (y) (hy : y ∈ X) (h : x % m = y % m) : x = y :=
    (s x hx y hy 0 (by decide) 0 (by decide) (by simpa using h)).1
  have s1 (x) (hx : x ∈ X) (y) (hy : y ∈ X) : x % m ≠ (y+210) % m :=
    fun h => absurd (s x hx y hy 0 (by decide) 1 (by decide) (by simpa using h)).2 (by decide)
  have ip : inj m (leftS m P) := by
    intro i hi j hj h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [submod (l x (p hx)), submod (l y (p hy))] at h
    rw [s0 x (p hx) y (p hy) h]
  have iq : inj m (rightS m Q) := by
    intro i hi j hj h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [s0 x (q hx) y (q hy) (by simpa using h)]
  have iz : inj m (onS m b Z) := by
    intro i hi j hj h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [(s x (z hx) y (z hy) 1 (by decide) 1 (by decide) (by simpa using h)).1]
  obtain ⟨i1,d1⟩ := joinInj ip iq (by
    intro i hi j hj h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [submod (l x (p hx)), Nat.add_mod_right] at h
    exact disjoint_left.mp d hx ((s0 x (p hx) y (q hy) h).symm ▸ hy))
  obtain ⟨i2,d2⟩ := joinInj i1 iz (by
    intro i hi j hj h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rcases mem_union.mp hi with hi|hi <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    · exact s1 x (p hx) y (z hy) (by simpa [submod (l x (p hx))] using h)
    · exact s1 x (q hx) y (z hy) (by simpa using h))
  obtain ⟨i3,d3⟩ := joinInj i2 u (by
    intro i hi j hj h
    simp only [mem_union] at hi
    rcases hi with (hi|hi)|hi <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    · exact a j hj x (p hx) 0 (by decide) (by simpa [submod (l x (p hx))] using h.symm)
    · exact a j hj x (q hx) 0 (by decide) (by simpa using h.symm)
    · exact a j hj x (z hx) 1 (by decide) (by simpa using h.symm))
  have cp : (leftS m P).card = P.card := card_image_of_injOn (by
    intro x hx y hy h
    have := l x (p hx)
    have := l y (p hy)
    dsimp at h
    omega)
  have cq : (rightS m Q).card = Q.card := card_image_of_injOn (by
    intro x _ y _ h
    dsimp at h
    omega)
  have cz : (onS m b Z).card = Z.card := card_image_of_injOn (by
    intro x _ y _ h
    dsimp at h
    omega)
  exact ⟨i3, by rw [A, card_union_of_disjoint d3, card_union_of_disjoint d2,
    card_union_of_disjoint d1, cp, cq, cz], d1, cp, cq, cz⟩

private def dest (m b c : ℕ) (X : Finset ℕ) :=
  X ∪ (X.image (fun x => x+210+c*m)) ∪ (X.image (fun x => x+420+b*m))

private theorem identify (s : Sep m X) (b c : ℕ) (x : ℕ) (hx : x ∈ X)
    (i : ℕ) (hi : i ≤ 2) (y : ℕ) (hy : y ∈ dest m b c X)
    (he : (x+210*i) % m = y % m) :
    y = if i = 0 then x else if i = 1 then x+210+c*m else x+420+b*m := by
  simp only [dest, mem_union] at hy
  rcases hy with (hy|hy)|hy
  · obtain ⟨rfl,rfl⟩ := s x hx y hy i hi 0 (by decide) (by simpa using he)
    simp
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨rfl,rfl⟩ := s x hx t ht i hi 1 (by decide) (by simpa using he)
    simp
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨rfl,rfl⟩ := s x hx t ht i hi 2 (by decide) (by simpa using he)
    simp

private def rows (m : ℕ) (G Y : Finset ℕ) (R : ℤ → Prop) :=
  G.filter fun a => ∃ y ∈ Y, a % m = y % m ∧ R ((y:ℤ)-a)

private theorem mem_ite_empty (v : ℕ) (p : Prop) [Decidable p] (S : Finset ℕ) :
    v ∈ (if p then S else ∅) ↔ p ∧ v ∈ S := by by_cases h : p <;> simp [h]

private theorem profile (b c : ℕ) (ha : batch m P Q Z U X) (R : ℤ → Prop) :
    rows m (A m b P Q Z U) (dest m b c X) R =
    (if R m then leftS m P else ∅) ∪ (if R (-(m:ℤ)) then rightS m Q else ∅) ∪
    (if R (((c:ℤ)-b)*m) then onS m b Z else ∅) := by
  obtain ⟨s,l,p,q,z,_,a,_⟩ := ha
  ext v
  simp only [rows, mem_filter, A, mem_union, mem_ite_empty]
  constructor
  · rintro ⟨(((hv|hv)|hv)|hv),y,hy,he,hr⟩
    · left; left
      refine ⟨?_,hv⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      have hl := l x (p hx)
      have := identify s b c x (p hx) 0 (by decide) y hy (by simpa [submod hl] using he)
      convert hr using 1
      simp at this
      omega
    · left; right
      refine ⟨?_,hv⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      have := identify s b c x (q hx) 0 (by decide) y hy (by simpa using he)
      convert hr using 1
      simp at this
      omega
    · right
      refine ⟨?_,hv⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      have := identify s b c x (z hx) 1 (by decide) y hy (by simpa using he)
      convert hr using 1
      rw [this]
      simp
      ring
    · simp only [dest, mem_union] at hy
      exfalso
      rcases hy with (hy|hy)|hy
      · exact a v hv y hy 0 (by decide) (by simpa using he)
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact a v hv x hx 1 (by decide) (by simpa using he)
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact a v hv x hx 2 (by decide) (by simpa using he)
  · rintro ((⟨hr,hv⟩|⟨hr,hv⟩)|⟨hr,hv⟩)
    · refine ⟨.inl (.inl (.inl hv)),?_⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      have hl := l x (p hx)
      refine ⟨x,mem_union_left _ (mem_union_left _ (p hx)),submod hl,?_⟩
      convert hr using 1
      omega
    · refine ⟨.inl (.inl (.inr hv)),?_⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      refine ⟨x,mem_union_left _ (mem_union_left _ (q hx)),by simp,?_⟩
      convert hr using 1
      omega
    · refine ⟨.inl (.inr hv),?_⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      refine ⟨x+210+c*m,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (z hx))),
        by simp,?_⟩
      convert hr using 1
      push_cast
      ring

private theorem countRows (G : Finset ℕ) (b c : ℕ) (s : Sep m X)
    (T : ℕ × ℕ → Prop) [DecidablePred T] (R : ℤ → Prop)
    (ht : ∀ x y : ℕ, T (x,y) ↔ x % m = y % m ∧ R ((y:ℤ)-x)) :
    ((G ×ˢ dest m b c X).filter T).card = (rows m G (dest m b c X) R).card := by
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    simp only [mem_filter, mem_product, ht] at h
    exact mem_filter.mpr ⟨h.1.1,y,h.1.2,h.2⟩
  · rintro ⟨x,y⟩ h ⟨v,w⟩ k (rfl : x = v)
    simp only [mem_filter, mem_product, ht] at h k
    have rep : ∃ t ∈ X, ∃ i : ℕ, i ≤ 2 ∧ (t+210*i) % m = y % m := by
      have hy := h.1.2
      simp only [dest, mem_union] at hy
      rcases hy with (hy|hy)|hy
      · exact ⟨y,hy,0,by decide,by simp⟩
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
        exact ⟨t,ht,1,by decide,by simp⟩
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
        exact ⟨t,ht,2,by decide,by simp⟩
    obtain ⟨t,ht,i,hi,he⟩ := rep
    rw [identify s b c t ht i hi y h.1.2 he,
      identify s b c t ht i hi w k.1.2 (he.trans (h.2.1.symm.trans k.2.1))]
  · intro x hx
    obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
    exact ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,(ht x y).mpr he⟩,rfl⟩

private theorem modDiff (x y m : ℕ) : x % m = y % m ↔ (m:ℤ) ∣ (y:ℤ)-x := by
  rw [← Int.modEq_iff_dvd]
  change _ ↔ (x:ℤ) % m = (y:ℤ) % m
  exact_mod_cast Iff.rfl

private theorem formula (b c : ℕ) (ha : batch m P Q Z U X) (hm : 0 < m) (j : ℤ) :
    hit m (A m b P Q Z U) (dest m b c X) j =
    ((if j = 1 then leftS m P else ∅) ∪ (if j = -1 then rightS m Q else ∅) ∪
     (if j = (c:ℤ)-b then onS m b Z else ∅)).card := by
  unfold hit corr
  rw [countRows _ b c ha.1 _ (fun z => z = j*m) (by
    intro x y
    exact ⟨fun h => ⟨(modDiff x y m).mpr (by rw [h]; exact dvd_mul_left _ _),h⟩, And.right⟩),
    profile b c ha]
  have hn : (m:ℤ) ≠ 0 := by omega
  have r (z : ℤ) : z*m = j*m ↔ j = z := by rw [mul_left_inj' hn, eq_comm]
  have r1 : (m:ℤ) = j*m ↔ j = 1 := by simpa using r 1
  have r2 : -(m:ℤ) = j*m ↔ j = -1 := by simpa using r (-1)
  simp only [r1,r2,r]

private theorem sides (b c : ℕ) (ha : batch m P Q Z U X) (hm : 0 < m)
    (hc : (c:ℤ)-b ≠ 1) (hc' : (c:ℤ)-b ≠ -1) :
    plus m (A m b P Q Z U) (dest m b c X) = leftS m P ∧
    minus m (A m b P Q Z U) (dest m b c X) = rightS m Q := by
  have hn : (m:ℤ) ≠ 0 := by omega
  have r1 : ((c:ℤ)-b)*m ≠ m := by simpa using mul_left_injective₀ hn |>.ne hc
  have r2 : ((c:ℤ)-b)*m ≠ -(m:ℤ) := by simpa using mul_left_injective₀ hn |>.ne hc'
  have h1 : (m:ℤ) ≠ -m := by omega
  constructor
  · refine Eq.trans ?_ ((profile b c ha (fun z => z = m)).trans (by simp [r1,h1.symm]))
    ext x
    simp only [plus, rows, mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ⟨x+m,h,by simp,by omega⟩,?_⟩
    rintro ⟨y,hy,_,he⟩
    rwa [show x+m = y by omega]
  · refine Eq.trans ?_ ((profile b c ha (fun z => z = -(m:ℤ))).trans (by simp [r2,h1]))
    ext x
    simp only [minus, rows, mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ⟨x-m,h.2,(submod h.1).symm,by omega⟩,?_⟩
    rintro ⟨y,hy,_,he⟩
    exact ⟨by omega,by rwa [show x-m = y by omega]⟩

theorem hits (m h b d e : ℕ) (P Q Z U X : Finset ℕ) (hm : 0 < m) (hb : h < 2*b) (hbe : Even b)
    (hd : 0 < d) (hdm : d ∣ m) (hem : e ∣ m)
    (ha : batch m P Q Z U X) (hf : bal d e P Q) :
    let G := A m b P Q Z U
    let Y := B m b X
    let W := C m b X
    inj m G ∧ G.card = P.card + Q.card + Z.card + U.card ∧
    (∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 2*j.natAbs ≤ h) → hit m G Y j = hit m G W j) ∧
    hit m G Y 1 = P.card ∧ hit m G Y (-1) = Q.card ∧
    plus m G Y = plus m G W ∧ minus m G Y = minus m G W ∧
    H m G Y = P.card + Q.card ∧ F m G Y d = P.card ∧ F m G Y e = 0 ∧
    hit m G Y 0 = 0 ∧ hit m G W 0 = Z.card := by
  dsimp only
  rw [show B m b X = dest m b 0 X by simp [B,dest], show C m b X = dest m b b X by rfl]
  obtain ⟨hi,hh,dis,cp,cq,cz⟩ := blocks b ha
  obtain ⟨u,hu⟩ := hbe
  have hp := sides b 0 ha hm (by omega) (by omega)
  have hq := sides b b ha hm (by omega) (by omega)
  have ht := fees m d e P Q _ _ hd hdm hem (fun x hx => ha.2.1 x (ha.2.2.1 hx)) hf hp.1 hp.2
  refine ⟨hi,hh,?_,?_,?_,hp.1.trans hq.1.symm,hp.2.trans hq.2.symm,?_,ht.1,ht.2,?_,?_⟩
  · intro j hj
    have h0 : j ≠ 0 ∧ j ≠ -(b:ℤ) := by
      rcases hj with ⟨v,hv⟩ | h' <;> omega
    rw [formula b 0 ha hm,formula b b ha hm]
    simp [h0.1,h0.2]
  · rw [formula b 0 ha hm]
    simp [show (1:ℤ) ≠ -b by omega,cp]
  · rw [formula b 0 ha hm]
    simp [show (-1:ℤ) ≠ -b by omega,cq]
  · unfold H
    rw [countRows _ b 0 ha.1 _ (fun z => ¬ ((2*m:ℕ):ℤ) ∣ z) (by
      intro x y
      simp only [ne_eq, modDiff]), profile b 0 ha]
    have h1 : ¬ ((2*m:ℕ):ℤ) ∣ (m:ℤ) := by
      exact_mod_cast (show ¬ 2*m ∣ m from fun h => by have := Nat.le_of_dvd hm h; omega)
    have h2 : ((2*m:ℕ):ℤ) ∣ ((0:ℕ) - (b:ℤ))*m := by
      refine ⟨-(u:ℤ),?_⟩
      rw [hu]
      push_cast
      ring
    rw [ite_eq_left h1, ite_eq_left (by simpa using h1), ite_eq_right (not_not.mpr h2), union_empty,
      card_union_of_disjoint dis,cp,cq]
  · rw [formula b 0 ha hm]
    simp [show b ≠ 0 by omega]
  · rw [formula b b ha hm]
    simp [cz]

end ShiftR
