import Conjectures.TriangleLogSaving.Gu02.Defs

open Finset Filter
open scoped Classical
noncomputable section
namespace ShiftR

private theorem adding (m d x : ℕ) (hd : d ∣ m) : (x+m) % d = x % d := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

theorem fees (m d e : ℕ) (P Q G Y : Finset ℕ) (hd : 0 < d) (hdm : d ∣ m) (hem : e ∣ m)
    (hl : ∀ x ∈ P, m ≤ x) (hf : bal d e P Q) (hp : plus m G Y = leftS m P)
    (hq : minus m G Y = rightS m Q) : F m G Y d = P.card ∧ F m G Y e = 0 := by
  have hpl (q i : ℕ) (h : q ∣ m) :
      ((leftS m P).filter fun x => x % q = i).card = (P.filter fun x => x % q = i).card := by
    symm
    refine card_bij' (fun x _ => x-m) (fun x _ => x+m) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem _ h1,by
        rw [← adding m q _ h, Nat.sub_add_cancel (hl _ h1), h2]⟩
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h1
      exact mem_filter.mpr ⟨by rwa [Nat.sub_add_cancel (hl _ hy)], (adding m q _ h).trans h2⟩
    · exact fun x hx => Nat.sub_add_cancel (hl _ (mem_filter.mp hx).1)
    · exact fun x _ => Nat.add_sub_cancel x m
  have hqr (q i : ℕ) (h : q ∣ m) :
      ((rightS m Q).filter fun x => x % q = i).card = (Q.filter fun x => x % q = i).card := by
    unfold rightS
    rw [filter_image]
    simp only [adding m q _ h]
    exact card_image_of_injective _ (fun _ _ eq => Nat.add_right_cancel eq)
  unfold F
  rw [hp,hq]
  constructor
  · calc
      _ = ∑ i ∈ range d, ((P.filter fun x => x % d = i).card) := by
        refine sum_congr rfl fun i hi => ?_
        rw [hpl d i hdm,hqr d i hdm, hf.1 _ hi,min_self]
      _ = P.card := by
        simpa using sum_fiberwise_of_maps_to (s := P) (t := range d) (g := fun x => x % d)
          (fun x _ => mem_range.mpr (Nat.mod_lt x hd)) (fun _ => (1:ℕ))
  · apply sum_eq_zero
    intro i _
    rw [hpl e i hem,hqr e i hem]
    by_cases h : (P.filter fun x => x % e = i).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      have hq' : (Q.filter fun x => x % e = i) = ∅ := by
        refine filter_eq_empty_iff.mpr ?_
        intro y hy e'
        exact hf.2 x hx y hy (hx'.trans e'.symm)
      simp [hq']
    · simp [not_nonempty_iff_eq_empty.mp h]
