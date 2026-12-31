import Conjectures.TriangleLogSaving.Lc06.Upper
import Conjectures.TriangleLogSaving.Lc06.ColData

namespace LC06
open Finset

def DiffClaim : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ x' ∈ U, ∀ y' ∈ U, x ≠ y → x' ≠ y' →
    (y+k-x) % k = (y'+k-x') % k → x=x' ∧ y=y' ∨ (x,y,x',y') ∈ collisions

namespace Shift

def hit (s : Bool) (x : ℕ) (b : Bits) : ℕ := if x ∈ Q s b then 1 else 0

theorem hit_lit (hmem : ∀ s x, (∀ b, x ∈ Q s b ↔ x ∈ Q s ∅) ∨
    ∃ i : Fin 5, (∀ b, x ∈ Q s b ↔ i ∈ b) ∨ (∀ b, x ∈ Q s b ↔ i ∉ b))
    (s : Bool) (x : ℕ) : Lit (hit s x) := by
  rcases hmem s x with h | ⟨i,h|h⟩
  · by_cases hx : x ∈ Q s ∅
    · have e : hit s x = fun _ => 1 := by
        funext b
        exact ite_eq_left ((h b).mpr hx)
      rw [e]
      exact Lit.one
    · have e : hit s x = fun _ => 0 := by
        funext b
        exact ite_eq_right (fun q => hx ((h b).mp q))
      rw [e]
      exact Lit.zero
  · have e : hit s x = bit i := by
      funext b
      simp only [hit, bit, h b]
    rw [e]
    exact Lit.pos i
  · have e : hit s x = fun b => if i ∈ b then 0 else 1 := by
      funext b
      simp only [hit, h b, ite_not]
    rw [e]
    exact Lit.neg i

theorem delta {x h : ℕ} (hx : x < k) (hh : h ∈ Icc 1 (k/2)) :
    x ≠ (x+h) % k ∧ ((x+h) % k + k - x) % k = h := by
  obtain ⟨hp, hu⟩ := mem_Icc.mp hh
  have ek : k = 3486784401 := rfl
  rw [ek] at hx hu ⊢
  omega

theorem count (s : Bool) (b : Bits) (h : ℕ) (F : Finset ℕ)
    (hc : ∀ x ∈ Q s b, (x+h) % k ∈ Q s b → x ∈ F) :
    C (Q s b) h = ∑ x ∈ F, hit s x b * hit s ((x+h) % k) b := by
  have he : (Q s b).filter (fun x => (x+h) % k ∈ Q s b) =
      F.filter (fun x => x ∈ Q s b ∧ (x+h) % k ∈ Q s b) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun hx => ⟨hc x hx.1 hx.2,hx⟩, fun hx => hx.2⟩
  unfold C
  rw [he, card_filter]
  refine sum_congr rfl ?_
  intro x _
  by_cases hx : x ∈ Q s b <;> simp [hit, hx]

def Exceptional : Finset ℕ :=
  {56970345, 119316825, 621606146, 688293900, 786854220, 920999721}

theorem exception_at (q : ℕ × ℕ × ℕ × ℕ) (hq : q ∈ collisions)
    (h : ℕ) (hh : h ∈ Icc 1 (k/2)) (he : (q.2.1+k-q.1) % k = h) :
    h ∈ Exceptional := by
  have hc : ∀ p ∈ collisions, (p.2.1+k-p.1) % k ≤ k/2 →
      (p.2.1+k-p.1) % k ∈ Exceptional := by decide +kernel
  rw [← he]
  exact hc q hq (he ▸ (mem_Icc.mp hh).2)

variable (ltU : ∀ x ∈ U, x < k) (subQ : ∀ s b, Q s b ⊆ U)
  (unq : DiffClaim)

include ltU subQ unq in
theorem single (s : Bool) (b : Bits) (h : ℕ) (hh : h ∈ Icc 1 (k/2))
    (hn : h ∉ Exceptional) (x y : ℕ) (hx : x ∈ U) (hy : y ∈ U)
    (he : (x+h) % k = y) :
    C (Q s b) h = hit s x b * hit s y b := by
  subst y
  obtain ⟨hne, hd⟩ := delta (ltU x hx) hh
  rw [count s b h {x} ?_, sum_singleton]
  intro a ha ha'
  have hu := subQ s b ha
  obtain ⟨hne', hd'⟩ := delta (ltU a hu) hh
  rcases unq x hx _ hy a hu _ (subQ s b ha') hne hne' (hd.trans hd'.symm) with eq|ex
  · exact mem_singleton.mpr eq.1.symm
  · exact (hn (exception_at _ ex h hh hd)).elim

include ltU subQ unq in
theorem double (s : Bool) (b : Bits) (h : ℕ) (hh : h ∈ Icc 1 (k/2))
    (x y x' y' : ℕ) (hx : x ∈ U) (hy : y ∈ U)
    (he : (x+h) % k = y) (he' : (x'+h) % k = y') (hn : x ≠ x')
    (hc : ∀ p ∈ collisions, p.1 = x → p.2.1 = y → p.2.2.1 = x') :
    C (Q s b) h = hit s x b * hit s y b + hit s x' b * hit s y' b := by
  subst y
  subst y'
  obtain ⟨hne, hd⟩ := delta (ltU x hx) hh
  rw [count s b h {x,x'} ?_, sum_pair hn]
  intro a ha ha'
  have hu := subQ s b ha
  obtain ⟨hne', hd'⟩ := delta (ltU a hu) hh
  rw [mem_insert, mem_singleton]
  rcases unq x hx _ hy a hu _ (subQ s b ha') hne hne' (hd.trans hd'.symm) with eq|ex
  · exact Or.inl eq.1.symm
  · exact Or.inr (hc _ ex rfl rfl)

end Shift
end LC06
