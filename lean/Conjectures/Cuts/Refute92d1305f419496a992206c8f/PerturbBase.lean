import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Base

open Finset
namespace AsymG

private lemma toCore {n x : ℕ} (hx : x ∈ B n) : x ≤ n ∧ n-x ∈ core n := by
  simp only [B, core, band, lo, hiB, mem_filter, mem_Icc] at hx ⊢
  exact ⟨by omega, ⟨by omega,by omega⟩,hx.2⟩

private lemma fromCore {n x : ℕ} (hx : x ∈ core n) : x ≤ n ∧ n-x ∈ B n := by
  simp only [B, core, band, lo, hiB, mem_filter, mem_Icc] at hx ⊢
  rw [show n-(n-x)=x by omega]
  exact ⟨by omega, ⟨⟨by omega,by omega⟩,by omega,by omega⟩,hx.2⟩

theorem core_card (n : ℕ) : (B n).card = (core n).card := by
  apply card_bij (fun x _ => n-x)
  · exact fun _ hx => (toCore hx).2
  · intro x hx y hy h
    have := (toCore hx).1
    have := (toCore hy).1
    omega
  · exact fun x hx => ⟨n-x,(fromCore hx).2,Nat.sub_sub_self (fromCore hx).1⟩

theorem core_cross (n : ℕ) (d : ℤ) : cross (B n) (B n) d = cross (core n) (core n) d := by
  unfold cross
  apply congrArg Nat.cast
  apply card_bij (fun t _ => (n-t.2,n-t.1))
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,mem_product] at h
    obtain ⟨hx,hx'⟩ := toCore h.1.1
    obtain ⟨hy,hy'⟩ := toCore h.1.2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hy',hx'⟩,by dsimp; omega⟩
  · rintro ⟨x,y⟩ h ⟨u,v⟩ h' e
    simp only [mem_filter,mem_product,Prod.mk.injEq] at h h' e ⊢
    have := (toCore h.1.1).1
    have := (toCore h.1.2).1
    have := (toCore h'.1.1).1
    have := (toCore h'.1.2).1
    omega
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,mem_product] at h
    obtain ⟨hx,hx'⟩ := fromCore h.1.1
    obtain ⟨hy,hy'⟩ := fromCore h.1.2
    exact ⟨(n-y,n-x), mem_filter.mpr ⟨mem_product.mpr ⟨hy',hx'⟩,by dsimp; omega⟩,
      Prod.ext (Nat.sub_sub_self hx) (Nat.sub_sub_self hy)⟩

end AsymG
