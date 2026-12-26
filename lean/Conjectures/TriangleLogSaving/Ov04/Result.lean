import Conjectures.TriangleLogSaving.Ow02.Result
import Conjectures.TriangleLogSaving.Ov04.Triangle

namespace OV04
open PairErasure Finset
open scoped Classical

def Separates (w : ℕ → ℝ) (C : Finset ℕ) : Prop :=
  ∀ X Y : ℕ → ℝ, Pos X → Pos Y → Same w X → Same w Y →
    (obs C X)^2 = (obs C Y)^2 → Equal X Y

def Choose (H : Finset (Finset ℕ)) : Prop :=
  ∀ w : ℕ → ℝ, Pos w → ∃ C ∈ H, Separates w C

private theorem obs_eq {X Y : ℕ → ℝ} (h : Equal X Y) (C : Finset ℕ) :
    obs C X = obs C Y := by
  unfold obs
  exact sum_congr rfl fun x hx => by rw [h x hx]

/- Pick a repair different from the one possible exception. If it
   identifies two distinct signals then its squared reading is constant
   on their entire fiber. Joint uniqueness leaves the other repair
   sufficient throughout the fiber. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem choose_of_unique {H : Finset (Finset ℕ)} (h : H ∈ OW02.sols)
    (uniq : OW02.unique H) : Choose H := by
  intro w pw
  let bad := OU02.winner (exception (∑ i ∈ variableSet w, i))
  obtain ⟨sub,two⟩ := mem_powersetCard.mp h
  obtain ⟨C,E,hH,ne⟩ : ∃ C E : Finset ℕ, H = {C,E} ∧ C ≠ bad := by
    obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp two
    by_cases ha : a = bad
    · exact ⟨b,a,eq.trans (pair_comm _ _),fun hb => ab (ha.trans hb.symm)⟩
    exact ⟨a,b,eq,ha⟩
  subst H
  have hc := sub (mem_insert_self _ _)
  by_cases sep : Separates w C
  · exact ⟨C,mem_insert_self _ _,sep⟩
  unfold Separates at sep
  push Not at sep
  obtain ⟨X,Y,px,py,sx,sy,coll,xy⟩ := sep
  have constant (Z : ℕ → ℝ) (pz : Pos Z) (sz : Same w Z) : (obs C X)^2 = (obs C Z)^2 := by
    by_contra hn
    have xz : ¬ Equal X Z := fun e => hn (by rw [obs_eq e C])
    have yz : ¬ Equal Y Z := fun e => hn (coll.trans (by rw [obs_eq e C]))
    exact ne (exceptional pw hc px py pz sx sy sz xy xz yz coll)
  refine ⟨E,mem_insert_of_mem (mem_singleton_self _),?_⟩
  intro U V pu pv su sv e
  apply uniq U V pu pv
  intro A ha
  rcases mem_union.mp ha with old|added
  · exact (su _ old).symm.trans (sv _ old)
  rw [mem_insert,mem_singleton] at added
  rcases added with rfl|rfl
  · exact (constant U pu su).symm.trans (constant V pv sv)
  · exact e

private theorem unique_of_choose {H : Finset (Finset ℕ)} (ch : Choose H) :
    OW02.unique H := by
  intro X Y px py h
  obtain ⟨C,hc,sep⟩ := ch X px
  exact sep X Y px py (fun _ _ => rfl) (fun U hu => h U (mem_union_left _ hu))
    (h C (mem_union_right _ hc))

set_option maxRecDepth 8192 in
theorem answer : (∃ H ∈ OW02.sols, Choose H) ∧ ∀ H ∈ OW02.sols, OW02.unique H ↔ Choose H := by
  have pos : 0 < OW02.both.card := by rw [OW02.answer.1]; decide
  obtain ⟨H,hH⟩ := card_pos.mp pos
  obtain ⟨h,good⟩ := mem_filter.mp hH
  exact ⟨⟨H,h,choose_of_unique h good⟩,fun _ hs => ⟨choose_of_unique hs,unique_of_choose⟩⟩

end OV04
