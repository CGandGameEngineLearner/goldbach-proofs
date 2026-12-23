import Mathlib
-- SPDX-License-Identifier: Apache-2.0

/-!
# Simultaneous double products and corners

This is a direct calculation in three coordinates of the given abelian
group. We use the triangular indices of Cohn, Kleinberg, Szegedy and Umans,
*Group-theoretic Algorithms for Matrix Multiplication*, §4. A set with no
three-term arithmetic progression selects rows for which the three
coincidences below force the three indices to agree.
-/

namespace DoubleProduct

open Finset
noncomputable section

structure Rows (I J : Type) where
  a : I → J
  b : I → J
  c : I → J
  apart : ∀ i j k, a j = a k → b k = b i → c i = c j → i = j ∧ j = k

section
variable {I J K : Type}

def Rows.map (p : Rows I J) (e : J ↪ K) : Rows I K where
  a := fun i => e (p.a i)
  b := fun i => e (p.b i)
  c := fun i => e (p.c i)
  apart i j k h₁ h₂ h₃ := p.apart i j k
    (e.injective h₁) (e.injective h₂) (e.injective h₃)

def Rows.restrict (p : Rows I J) (e : K ↪ I) : Rows K J where
  a := fun k => p.a (e k)
  b := fun k => p.b (e k)
  c := fun k => p.c (e k)
  apart i j k h₁ h₂ h₃ := by
    obtain ⟨h, h'⟩ := p.apart (e i) (e j) (e k) h₁ h₂ h₃
    exact ⟨e.injective h, e.injective h'⟩

def triangular (m : ℕ) (T : Finset ℕ) (h : T ⊆ range m)
    (free : ThreeAPFree (T : Set ℕ)) : Rows (Fin m × T) (Fin (3*m+1)) where
  a x := ⟨x.1.val+x.2.val, by have := mem_range.mp (h x.2.property); omega⟩
  b x := ⟨3*m-2*x.1.val-x.2.val, by omega⟩
  c x := ⟨x.1.val, by omega⟩
  apart := by
    rintro ⟨i,t⟩ ⟨j,u⟩ ⟨k,v⟩ h₁ h₂ h₃
    have ht := mem_range.mp (h t.property)
    have hu := mem_range.mp (h u.property)
    have hv := mem_range.mp (h v.property)
    simp only [Fin.mk.injEq] at h₁ h₂ h₃
    have htu : t.val = u.val := free t.property u.property v.property (by omega)
    have huv : u.val = v.val := by omega
    have hij : i = j := Fin.ext h₃
    have hjk : j = k := by omega
    exact ⟨Prod.ext hij (Subtype.ext htu), Prod.ext hjk (Subtype.ext huv)⟩

theorem rows_exist (m r : ℕ) [Fintype J] (hJ : 3*m+1 ≤ Fintype.card J)
    (hr : r ≤ m * rothNumberNat m) : Nonempty (Rows (Fin r) J) := by
  obtain ⟨T,hT,hc,hf⟩ := rothNumberNat_spec m
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (3*m+1)) ≤ Fintype.card J by simpa only [Fintype.card_fin])
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card (Fin m × T) by
      simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, hc])
  exact ⟨((triangular m T hT hf).map e).restrict f⟩

end
end
end DoubleProduct
