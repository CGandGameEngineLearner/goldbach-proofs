import Conjectures.TriangleLogSaving.Gv04.Defs

-- The interval and shifted rows are from Gu03 by kamyururi.
open Finset SiftU3
namespace LiftM

private theorem far {n m H x y : ℕ} (hn : 1024 ≤ n) (ha : x ∈ AA n)
    (hp : (x ∈ BB n ∧ y ∈ SS n) ∨ (y ∈ BB n ∧ x ∈ SS n))
    (he : x % (2*m) = y % (2*m)) (hne : x ≠ y) (hf : x ∉ close n m H) :
    (H:ℝ)^2 ≤ (((y/(2*m) : ℕ):ℝ) - ((x/(2*m) : ℕ):ℝ))^2 := by
  obtain ⟨hx,hprime⟩ := mem_filter.mp ha
  simp only [BB, SS, mem_filter] at hp
  have hy : y ∈ interval n := by tauto
  have hx' := mem_filter.mp hx
  have hy' := mem_filter.mp hy
  have hpow : n < x.minFac ^ 4 := by
    rw [hprime.minFac_eq]
    have h : 4 < x := by omega
    have h2 : 4*x < x^2 := by nlinarith
    exact lt_of_le_of_lt (by omega : n ≤ 4*x)
      (h2.trans_le (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)))
  let a := x/(2*m)
  let b := y/(2*m)
  have eq : (y:ℤ) = x + ((b:ℤ)-a)*(2*(m:ℤ)) := by
    have xx : (x:ℤ) = (x % (2*m) : ℕ) + (2*(m:ℤ))*a := by
      exact_mod_cast (Nat.mod_add_div x (2*m)).symm
    have yy : (y:ℤ) = (y % (2*m) : ℕ) + (2*(m:ℤ))*b := by
      exact_mod_cast (Nat.mod_add_div y (2*m)).symm
    rw [he] at xx
    linarith
  have build (s : ℤ) (j : ℕ) (hs : s ∈ ({1,-1} : Finset ℤ))
      (hj : 1 ≤ j) (hd : s*j = (b:ℤ)-a) : H < j := by
    by_contra! h
    apply hf
    refine mem_biUnion.mpr ⟨s, hs, mem_biUnion.mpr ⟨j, ?_, ?_⟩⟩
    · apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hj,h⟩, ?_⟩
      rw [hd]
      omega
    · apply mem_filter.mpr
      exact ⟨mem_filter.mpr ⟨hx,hpow⟩,y,hy,by rw [hd]; exact eq,by tauto⟩
  change (H:ℝ)^2 ≤ ((b:ℝ) - a)^2
  rcases lt_trichotomy a b with h|h|h
  · have e := build 1 (b-a) (by simp) (by omega) (by rw [one_mul]; omega)
    have h' : (H:ℝ) + a ≤ b := by exact_mod_cast (by omega : H + a ≤ b)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · rw [h,sub_self,zero_mul,add_zero] at eq
    omega
  · have e := build (-1) (a-b) (by simp) (by omega) (by rw [neg_one_mul]; omega)
    have h' : (H:ℝ) + b ≤ a := by exact_mod_cast (by omega : H + b ≤ a)
    rw [← neg_sq ((b:ℝ)-a)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

private theorem singleMass {m r x : ℕ} {S : Finset ℕ} (hs : fibre m r S = {x}) :
    mass m S r = ((x/(2*m) : ℕ):ℝ) := by
  unfold mass
  rw [← sum_filter, show S.filter (fun z => z % (2*m) = r) = {x} from hs, sum_singleton]

private theorem side {n m H : ℕ} (hn : 1024 ≤ n) (hm : 0 < m) (P Q : Finset ℕ)
    (ho : (P = BB n ∧ Q ⊆ SS n) ∨ (Q = BB n ∧ P ⊆ SS n))
    (hist : ∀ r ∈ range (2*m), (fibre m r P).card = (fibre m r Q).card) :
    (((AA n ∩ P).card:ℝ) - ((AA n ∩ Q).card:ℝ) - (close n m H).card -
      (many n m).card) * (H:ℝ)^2 ≤ value m P Q := by
  let D := ((AA n ∩ P) \ (AA n ∩ Q)) \ (close n m H ∪ many n m)
  let f := fun x : ℕ => x % (2*m)
  have fr (x) : f x ∈ range (2*m) := mem_range.mpr (Nat.mod_lt _ (by positivity))
  have good (x) (hx : x ∈ D) :
      fibre m (f x) P = {x} ∧
      (H:ℝ)^2 ≤ (mass m Q (f x) - mass m P (f x))^2 := by
    simp only [D, mem_sdiff, mem_inter, mem_union, not_or] at hx
    obtain ⟨⟨⟨ha,hp⟩,hq⟩,hf,hw⟩ := hx
    have hu : x ∈ BB n ∪ SS n := by
      rcases ho with ⟨rfl,_⟩|⟨_,h⟩
      · exact mem_union_left _ hp
      · exact mem_union_right _ (h hp)
    have hlt : (fibre m (f x) (BB n)).card < 2 := by
      by_contra! h
      exact hw (mem_filter.mpr ⟨mem_inter.mpr ⟨ha,hu⟩,h⟩)
    have hx' : x ∈ fibre m (f x) P := mem_filter.mpr ⟨hp,rfl⟩
    have h1 : (fibre m (f x) P).card = 1 := by
      have hpos := card_pos.mpr ⟨x,hx'⟩
      have hEq := hist (f x) (fr x)
      rcases ho with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    have hP : fibre m (f x) P = {x} := by
      obtain ⟨z,hz⟩ := card_eq_one.mp h1
      rw [hz] at hx' ⊢
      rw [mem_singleton.mp hx']
    obtain ⟨y,hQ⟩ := card_eq_one.mp ((hist (f x) (fr x)).symm.trans h1)
    have hy : y ∈ fibre m (f x) Q := by rw [hQ]; simp
    obtain ⟨hyq,hyf⟩ := mem_filter.mp hy
    refine ⟨hP, ?_⟩
    rw [singleMass hQ, singleMass hP]
    refine far hn ha ?_ hyf.symm (fun e => hq ⟨ha,e.symm ▸ hyq⟩) hf
    rcases ho with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact Or.inl ⟨hp,h hyq⟩
    · exact Or.inr ⟨hyq,h hp⟩
  have inj : Set.InjOn f D := by
    intro x hx y hy e
    have h := (good x hx).1
    rw [e,(good y hy).1] at h
    simpa using h.symm
  have sub : AA n ∩ P ⊆ D ∪ (AA n ∩ Q) ∪ close n m H ∪ many n m := by
    intro x hx
    simp only [D, mem_sdiff, mem_union]
    tauto
  have cnt : (AA n ∩ P).card ≤ D.card + (AA n ∩ Q).card + (close n m H).card +
      (many n m).card := by
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)) le_rfl))
  have cr : ((AA n ∩ P).card:ℝ) ≤ D.card + ((AA n ∩ Q).card:ℝ) +
      (close n m H).card + (many n m).card := by exact_mod_cast cnt
  calc
    _ ≤ (D.card:ℝ) * (H:ℝ)^2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ∑ _x ∈ D, (H:ℝ)^2 := by simp
    _ ≤ ∑ x ∈ D, (mass m Q (f x) - mass m P (f x))^2 :=
      sum_le_sum fun x hx => (good x hx).2
    _ = ∑ r ∈ D.image f, (mass m Q r - mass m P r)^2 := by rw [sum_image inj]
    _ ≤ value m P Q := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        obtain ⟨x,_,rfl⟩ := mem_image.mp hr
        exact fr x
      · exact fun _ _ _ => sq_nonneg _

theorem energy (n m H : ℕ) (hn : 1024 ≤ n) (hm : 0 < m) (C : Finset ℕ)
    (hc : C ⊆ SS n)
    (hist : ∀ r ∈ range (2*m), (fibre m r (BB n)).card = (fibre m r C).card) :
    (|((AA n ∩ BB n).card:ℝ) - ((AA n ∩ C).card:ℝ)| - (close n m H).card -
      (many n m).card) * (H:ℝ)^2 ≤ value m (BB n) C := by
  rcases le_total ((AA n ∩ C).card:ℝ) ((AA n ∩ BB n).card:ℝ) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact side hn hm _ _ (Or.inl ⟨rfl,hc⟩) hist
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    refine (side (H := H) hn hm C (BB n) (Or.inr ⟨rfl,hc⟩)
      (fun r hr => (hist r hr).symm)).trans_eq ?_
    exact sum_congr rfl fun _ _ => by rw [sub_sq_comm]

end LiftM
