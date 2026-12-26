import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Independent

namespace RankDescent
open Finset

private def entry (U : Finset ℤ) (x : ℤ) : ℤ := if x ∈ U then x else 0

private theorem entry_pair (U V : Finset ℤ) {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    let s := |(entry U a - entry V a) + (entry U b - entry V b)|
    (s = 0 ∧ (a ∈ U ↔ a ∈ V) ∧ (b ∈ U ↔ b ∈ V)) ∨
      s = a ∨ s = b ∨ s = b - a ∨ s = b + a := by
  dsimp only [entry]
  split_ifs <;> simp_all [abs_eq_max_neg] <;> omega

private theorem four_sum {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (U : Finset ℤ) (hU : U ⊆ {a, b, c, d}) :
    U.sum id = entry U a + (entry U b + (entry U c + entry U d)) := by
  have hh : ({a,b,c,d} : Finset ℤ).filter (· ∈ U) = U := by
    ext x
    exact mem_filter.trans ⟨And.right, fun hx => ⟨hU hx, hx⟩⟩
  calc
    _ = (({a,b,c,d} : Finset ℤ).filter (· ∈ U)).sum id := congrArg (fun S => S.sum id) hh.symm
    _ = _ := by
      rw [sum_filter]
      simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, or_self,
        not_false_eq_true, id_eq, entry, hab.ne, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne,
        hbc.ne, (hbc.trans hcd).ne, hcd.ne]

private theorem independent_four_odd {a b c d : ℤ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (oa : Odd a) (ob : Odd b) (oc : Odd c) (od : Odd d)
    (hne : d ≠ a + b + c) (hne' : d ≠ b + c - a) :
    RankDescentLift.Independent ({a,b,c,d} : Finset ℤ) := by
  intro U hU V hV heq
  rw [four_sum hab hbc hcd U hU, four_sum hab hbc hcd V hV] at heq
  have hsum : |(entry U a - entry V a) + (entry U b - entry V b)| =
      |(entry U c - entry V c) + (entry U d - entry V d)| := by
    rw [← abs_neg ((entry U c - entry V c) + (entry U d - entry V d))]
    congr 1
    omega
  have h₁ := entry_pair U V ha hab
  have h₂ := entry_pair U V ((ha.trans hab).trans hbc) hcd
  dsimp only at h₁ h₂
  rw [hsum] at h₁
  have hmem : (a ∈ U ↔ a ∈ V) ∧ (b ∈ U ↔ b ∈ V) ∧
      (c ∈ U ↔ c ∈ V) ∧ (d ∈ U ↔ d ∈ V) := by
    obtain ⟨u, hu⟩ := oa
    obtain ⟨v, hv⟩ := ob
    obtain ⟨w, hw⟩ := oc
    obtain ⟨z, hz⟩ := od
    rcases h₁ with ⟨_, h₁, h₂'⟩ | _ | _ | _ | _ <;>
      rcases h₂ with ⟨_, h₃, h₄⟩ | _ | _ | _ | _ <;> first | exact ⟨h₁,h₂',h₃,h₄⟩ | omega
  obtain ⟨hₐ,h_b,h_c,h_d⟩ := hmem
  ext x
  by_cases hx : x ∈ ({a,b,c,d} : Finset ℤ)
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · exact iff_of_false (fun h => hx (hU h)) (fun h => hx (hV h))

private theorem take_least {S : Finset ℤ} (h : 0 < S.card) :
    ∃ a ∈ S, ∃ T ⊆ S, T.card + 1 = S.card ∧ ∀ b ∈ T, a < b := by
  let a := S.min' (card_pos.mp h)
  have ha : a ∈ S := min'_mem _ _
  refine ⟨a,ha,S.erase a,erase_subset _ _,card_erase_add_one ha,?_⟩
  intro b hb
  obtain ⟨hne,hb'⟩ := mem_erase.mp hb
  exact lt_of_le_of_ne (min'_le _ _ hb') hne.symm

/-- Among five positive odd integers some four have distinct subset sums. -/
theorem odd_three (O : Finset ℤ) (ho : ∀ i ∈ O, 0 < i ∧ Odd i) (hd : dim O ≤ 3) :
    O.card ≤ 4 := by
  by_contra! h
  obtain ⟨a,ha,S,hS,cs,las⟩ := take_least (S := O) (by omega)
  obtain ⟨b,hb,T,hT,ct,lbt⟩ := take_least (S := S) (by omega)
  obtain ⟨c,hc,U,hU,cu,lcu⟩ := take_least (S := T) (by omega)
  obtain ⟨d,hdU,V,hV,cv,ldv⟩ := take_least (S := U) (by omega)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < V.card by omega)
  have hab := las b hb
  have hbc := lbt c hc
  have hcd := lcu d hdU
  have hde := ldv e he
  have heO := hS (hT (hU (hV he)))
  -- With a and e fixed, every interior pair would have one of two sums.
  have bad (x y : ℤ) (hx : x ∈ O) (hy : y ∈ O) (hax : a < x) (hxy : x < y)
      (hye : y < e) : e = a + x + y ∨ e = x + y - a := by
    by_contra! hbad
    have hi := independent_four_odd (ho a ha).1 hax hxy hye
      (ho a ha).2 (ho x hx).2 (ho y hy).2 (ho e heO).2 hbad.1 hbad.2
    have sub : ({a,x,y,e} : Finset ℤ) ⊆ O := by
      exact insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hx,
        insert_subset_iff.mpr ⟨hy, singleton_subset_iff.mpr heO⟩⟩⟩
    have hh := (le_dim sub hi).trans hd
    simp [hax.ne,(hax.trans hxy).ne,((hax.trans hxy).trans hye).ne,
      hxy.ne,(hxy.trans hye).ne,hye.ne] at hh
  have hbO := hS hb
  have hcO := hS (hT hc)
  have hdO := hS (hT (hU hdU))
  have h₁ := bad b c hbO hcO hab hbc (hcd.trans hde)
  have h₂ := bad b d hbO hdO hab (hbc.trans hcd) hde
  have h₃ := bad c d hcO hdO (hab.trans hbc) hcd hde
  omega

end RankDescent
