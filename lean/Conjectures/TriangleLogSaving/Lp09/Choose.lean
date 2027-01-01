import Mathlib
import Conjectures.TriangleLogSaving.Lp09.Switch

namespace LP09
open DC1429 DN1439 LP1446

/- If three positive vertices have a silent debit, they and the base
vertex already use all four colors unless a solution has been found. -/
theorem four_colors (U P : Nat → V) (good : Finset Nat)
    (hcard : 3 ≤ good.card) (hsmall : ∀ g ∈ good, g < 17)
    (hsilent : ∀ g ∈ good, P (g+1) = 0) :
    ∃ a b : Nat, a < 18 ∧ b < 18 ∧ 1 ≤ b ∧ a ≠ b ∧ U a = U b - P b := by
  let B := insert 0 (good.image Nat.succ)
  have desc (j : Nat) (hj : j ∈ B) : j < 18 ∧ (1 ≤ j → P j = 0) := by
    rcases Finset.mem_insert.mp hj with eq|hj
    · subst j
      exact ⟨by decide,by omega⟩
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨Nat.succ_lt_succ (hsmall g hg),fun _ => hsilent g hg⟩
  have hc : 4 ≤ B.card := by
    have nmem : 0 ∉ good.image Nat.succ := by simp
    rw [Finset.card_insert_of_notMem nmem,Finset.card_image_of_injective _ Nat.succ_injective]
    omega
  have four : Fintype.card V = 4 := by rw [Fintype.card_prod,ZMod.card]
  by_contra hn
  have inj : Set.InjOn U (B : Set Nat) := by
    intro a ha b hb he
    by_contra ne
    rcases lt_or_ge 0 b with h|h
    · exact hn ⟨a,b,(desc _ ha).1,(desc _ hb).1,h,ne,by rw [(desc _ hb).2 h,sub_zero,he]⟩
    · have pa : 1 ≤ a := by omega
      exact hn ⟨b,a,(desc _ hb).1,(desc _ ha).1,pa,Ne.symm ne,by rw [(desc _ ha).2 pa,sub_zero,he]⟩
  have hsize := Finset.card_image_iff.mpr inj
  have small := Finset.card_le_univ (B.image U)
  have full : B.image U = Finset.univ := Finset.eq_univ_of_card _ (by omega)
  have out : ∃ b ∈ Finset.Icc 1 17, b ∉ B := by
    by_contra! h
    have he := Finset.card_le_card (show Finset.Icc 1 17 ⊆ B from fun _ hb => h _ hb)
    rw [show (Finset.Icc 1 17).card = 17 by decide] at he
    omega
  obtain ⟨b,hb,hb'⟩ := out
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hb
  have mem : U b - P b ∈ B.image U := by rw [full]; exact Finset.mem_univ _
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp mem
  exact hn ⟨a,b,(desc _ ha).1,by omega,lo,by rintro rfl; contradiction,he⟩

def alarm (D : Cut) (h g : Nat) :=
  (contacts D (h % 15015) g).testBit (h / 15015)

theorem missed {h g : Nat} (D : Cut)
    (hh : h ∈ Finset.Icc 1 (k / 2)) (hg : g < 17)
    (off : alarm D h g = false) : ∀ x ∈ support g, ¬ Hit h x := by
  intro x hx hit
  obtain ⟨u,hu⟩ := all_covered g hg x hx
  have hx' : x ∈ A := Finset.union_subset (inventory.1 _) (inventory.2.1 _) hx
  have yes : alarm D h g = true := hit_contact D (Finset.mem_Icc.mp hh).2 hx' hit hu
  exact Bool.false_ne_true (off.symm.trans yes)

theorem quiet_stamp {h t g : Nat} (D E : Cut)
    (hh : h ∈ Finset.Icc 1 (k / 2)) (ht : t ∈ Finset.Icc 1 (k / 2)) (hg : g < 17)
    (hd : alarm D h g = false) (he : alarm E t g = false) :
    stamp h t (g+1+17) = 0 := by
  have hc (S : Finset Nat) (hs : S ⊆ support g) : color h t S = 0 := by
    have a := quiet (S := S) (h := h) (fun x hx => missed D hh hg hd x (hs hx))
    have b := quiet (S := S) (h := t) (fun x hx => missed E ht hg he x (hs hx))
    rw [color,a,b,Prod.mk_zero_zero]
  rw [show g+1+17 = g+18 by omega,stamp,hc _ Finset.subset_union_left,
      hc _ Finset.subset_union_right,sub_zero]

theorem three_spare (a b : Nat → Bool)
    (ha : ∑ g ∈ Finset.range 17, (a g).toNat ≤ 7)
    (hb : ∑ g ∈ Finset.range 17, (b g).toNat ≤ 7) :
    3 ≤ ((Finset.range 17).filter (fun g => a g = false ∧ b g = false)).card := by
  let f (g : Nat) := a g = false ∧ b g = false
  have low : (∑ g ∈ Finset.range 17, if f g then 1 else 0) +
      (∑ g ∈ Finset.range 17, (a g).toNat) + (∑ g ∈ Finset.range 17, (b g).toNat) ≥ 17 := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    have num : ∑ _g ∈ Finset.range 17, (1 : Nat) = 17 := by simp
    apply le_trans num.ge
    apply Finset.sum_le_sum
    intro g _
    unfold f
    cases a g <;> cases b g <;> decide
  rw [Finset.card_filter]
  unfold f at low
  omega

theorem realize (hv : Verified 0 15015) (h t : Nat)
    (hh : h ∈ Finset.Icc 1 (k / 2)) (ht : t ∈ Finset.Icc 1 (k / 2)) :
    Pack h t (fun _ => True) 0 1 0 := by
  obtain ⟨D,hd⟩ := counted h hh hv
  obtain ⟨E,he⟩ := counted t ht hv
  have low := three_spare (alarm D h) (alarm E t) hd he
  obtain ⟨a,b,ha,hb,hp,ne,ec⟩ :=
    four_colors (tone h t) (fun j => stamp h t (j+17)) _ low
      (fun _ hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      (fun g hg => quiet_stamp D E hh ht (Finset.mem_range.mp (Finset.mem_filter.mp hg).1)
        (Finset.mem_filter.mp hg).2.1 (Finset.mem_filter.mp hg).2.2)
  exact balanced ha hb hp ne ec

theorem collision (hv : Verified 0 15015) (h t : Nat)
    (hh : h ∈ Finset.Icc 1 (k / 2)) (ht : t ∈ Finset.Icc 1 (k / 2)) :
    ∃ S T : Finset Nat, S ⊆ A ∧ T ⊆ A ∧
      (∀ d ∈ Finset.Icc 1 lim, divs S d = divs T d) ∧
      readout S h = readout T h ∧ readout S t = readout T t ∧ mass S = mass T + 1 := by
  obtain ⟨S,T,sa,ta,_,_,dv,mg,eq⟩ := realize hv h t hh ht
  have ec := sub_eq_zero.mp eq
  rw [color,color,Prod.mk.injEq] at ec
  refine ⟨S,T,sa,ta,?_,readout_eq sa ta h ec.1,
    readout_eq sa ta t ec.2,by omega⟩
  intro d hd
  have e : (divs S d : ℤ) - divs T d = 0 := dv d hd
  omega

end LP09
