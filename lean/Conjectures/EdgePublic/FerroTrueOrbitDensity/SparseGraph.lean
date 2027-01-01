import Mathlib

noncomputable section
namespace FTOD
open Finset
open scoped Classical

structure Conflicts (J : Type*) where
  nbr : J → Finset J
  irrefl : ∀ x, x ∉ nbr x
  symm : ∀ {x y}, x ∈ nbr y → y ∈ nbr x

namespace Conflicts
variable {J : Type*} (G : Conflicts J)

def isolated (A : Finset J) : Finset J :=
  A.filter (fun x => ∀ y ∈ A, y ∉ G.nbr x)

def remainder (A : Finset J) : Finset J := A \ G.isolated A

def Dense (A : Finset J) : Prop := ∀ x ∈ A, ∃ y ∈ A, y ∈ G.nbr x

def Independent (A : Finset J) : Prop := G.isolated A = A

def Degree (d : ℕ) : Prop := ∀ x, (G.nbr x).card ≤ d

theorem isolated_sub (A : Finset J) : G.isolated A ⊆ A := filter_subset _ _

theorem rem_sub (A : Finset J) : G.remainder A ⊆ A := sdiff_subset

theorem rem_union (A : Finset J) : G.remainder A ∪ G.isolated A = A :=
  sdiff_union_of_subset (G.isolated_sub A)

theorem rem_card (A : Finset J) :
    (G.remainder A).card + (G.isolated A).card = A.card := by
  rw [remainder,card_sdiff_of_subset (G.isolated_sub A)]
  exact Nat.sub_add_cancel (card_le_card (G.isolated_sub A))

theorem isolated_independent (A : Finset J) : G.Independent (G.isolated A) := by
  refine Subset.antisymm (G.isolated_sub _) ?_
  intro x hx
  exact mem_filter.mpr ⟨hx,fun y hy => (mem_filter.mp hx).2 y (G.isolated_sub A hy)⟩

theorem independent_iff {A : Finset J} :
    G.Independent A ↔ ∀ x ∈ A, ∀ y ∈ A, y ∉ G.nbr x := by
  constructor
  · intro h x hx
    have ht : x ∈ G.isolated A := h.symm ▸ hx
    exact (mem_filter.mp ht).2
  · intro h
    exact Subset.antisymm (G.isolated_sub _) (fun x hx => mem_filter.mpr ⟨hx,h _ hx⟩)

theorem rem_dense (A : Finset J) : G.Dense (G.remainder A) := by
  intro x hx
  obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
  have he : ∃ y ∈ A, y ∈ G.nbr x := by
    by_contra! hh
    exact hn (mem_filter.mpr ⟨hx',hh⟩)
  obtain ⟨y,hy,hyx⟩ := he
  exact ⟨y,mem_sdiff.mpr ⟨hy,fun he => (mem_filter.mp he).2 x hx' (G.symm hyx)⟩,hyx⟩

private theorem remove_pair {x : J} {A : Finset J}
    (h : G.Dense (insert x A)) :
    ∃ y ∈ G.nbr x, y ∈ A ∧ G.isolated (A.erase y) ⊆ G.nbr x ∪ G.nbr y := by
  obtain ⟨y,hy,hyx⟩ := h x (mem_insert_self _ _)
  have hya : y ∈ A := (mem_insert.mp hy).resolve_left (fun e => G.irrefl x (e ▸ hyx))
  refine ⟨y,hyx,hya,?_⟩
  intro z hz
  obtain ⟨hz',hn⟩ := mem_filter.mp hz
  obtain ⟨w,hw,hwz⟩ := h z (mem_insert_of_mem (mem_erase.mp hz').2)
  rcases mem_insert.mp hw with rfl|hw
  · exact mem_union_left _ (G.symm hwz)
  by_cases hwy : w = y
  · exact mem_union_right _ (G.symm (hwy ▸ hwz))
  exact (hn w (mem_erase.mpr ⟨hwy,hw⟩) hwz).elim

theorem sum_cover {α γ : Type*} {s : Finset α} {t : Finset γ}
    {f : α → ℝ} {g : γ → ℝ} (π : γ → α) (hg : ∀ b ∈ t, 0 ≤ g b)
    (hc : ∀ a ∈ s, ∃ b ∈ t, π b = a ∧ f a ≤ g b) :
    (∑ a ∈ s, f a) ≤ ∑ b ∈ t, g b := by
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, if π b = a then g b else 0 := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨b,hb,e,h⟩ := hc a ha
      refine le_trans ?_ (single_le_sum (fun j hj => ?_) hb)
      · simpa only [e,ite_true] using h
      · split
        · exact hg _ hj
        · exact le_rfl
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun b hb => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact hg _ hb

def clusters (S : Finset J) (t : ℝ) : ℝ :=
  ∑ A ∈ S.powerset with G.Dense A, t ^ A.card

theorem clusters_nn (S : Finset J) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ G.clusters S t :=
  sum_nonneg fun _ _ => pow_nonneg ht _

private theorem charge_pairs {S : Finset J} {x : J} (hx : x ∉ S) {t : ℝ} (ht : 0 ≤ t) :
    (∑ A ∈ S.powerset with G.Dense (insert x A), t ^ (insert x A).card) ≤
    ∑ y ∈ G.nbr x, ∑ D ∈ (G.nbr x ∪ G.nbr y).powerset,
      ∑ C ∈ S.powerset with G.Dense C, t^2 * t^D.card * t^C.card := by
  rw [sum_sigma']
  simp_rw [sum_sigma']
  refine sum_cover (fun p => insert p.1.1 (p.2 ∪ p.1.2)) (fun _ _ => by positivity) ?_
  intro A hA
  obtain ⟨hAs,ha⟩ := mem_filter.mp hA
  have hs := mem_powerset.mp hAs
  have hx' : x ∉ A := fun h => hx (hs h)
  obtain ⟨y,hy,hya,hb⟩ := G.remove_pair ha
  let B := A.erase y
  refine ⟨⟨⟨y,G.isolated B⟩,G.remainder B⟩,mem_sigma.mpr ⟨mem_sigma.mpr ⟨hy,
    mem_powerset.mpr hb⟩,mem_filter.mpr ⟨mem_powerset.mpr ((G.rem_sub B).trans
      ((erase_subset _ _).trans hs)),G.rem_dense B⟩⟩,?_,?_⟩
  · exact (congrArg (insert y) (G.rem_union B)).trans (insert_erase hya)
  · change t ^ (insert x A).card ≤ t^2 * t^(G.isolated B).card * t^(G.remainder B).card
    rw [← pow_add,← pow_add,card_insert_of_notMem hx']
    have ha' : B.card + 1 = A.card := card_erase_add_one hya
    have hsum := G.rem_card B
    exact le_of_eq (congrArg (fun n : ℕ => t^n) (by omega))

lemma clusters_step {S : Finset J} {x : J} (hx : x ∉ S)
    {d : ℕ} (hd : G.Degree d) {t : ℝ} (ht : 0 ≤ t) :
    G.clusters (insert x S) t ≤
      (1 + (d:ℝ)*t^2*(1+t)^(2*d)) * G.clusters S t := by
  have hn := G.clusters_nn S ht
  rw [clusters,sum_filter,sum_powerset_insert hx]
  rw [add_mul,one_mul,clusters,sum_filter]
  refine add_le_add le_rfl ?_
  rw [← sum_filter]
  refine (G.charge_pairs hx ht).trans ?_
  have hh (y : J) :
      (∑ D ∈ (G.nbr x ∪ G.nbr y).powerset, ∑ C ∈ S.powerset with G.Dense C,
        t^2 * t^D.card * t^C.card) ≤ t^2 * (1+t)^(2*d) * G.clusters S t := by
    rw [show (∑ D ∈ (G.nbr x ∪ G.nbr y).powerset, ∑ C ∈ S.powerset with G.Dense C,
        t^2 * t^D.card * t^C.card) =
        t^2 * (∑ D ∈ (G.nbr x ∪ G.nbr y).powerset, t^D.card) * G.clusters S t by
          simp only [clusters,mul_sum,sum_mul]
          rw [sum_comm]]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)) hn
    have hp := prod_one_add (f := fun _ : J => t) (G.nbr x ∪ G.nbr y)
    simp only [prod_const] at hp
    rw [← hp]
    exact pow_le_pow_right₀ (by linarith) ((card_union_le _ _).trans
      (by simpa only [two_mul] using Nat.add_le_add (hd x) (hd y)))
  refine (sum_le_card_nsmul _ _ _ fun y _ => hh y).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd x)) (by positivity)).trans_eq ?_
  rw [clusters,sum_filter]
  ring

theorem clusters_le {d : ℕ} (hd : G.Degree d) {t : ℝ} (ht : 0 ≤ t) (S : Finset J) :
    G.clusters S t ≤ (1+(d:ℝ)*t^2*(1+t)^(2*d))^S.card := by
  induction S using Finset.induction_on with
  | empty => rw [clusters,sum_filter]; simp [Dense]
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx,pow_succ']
    exact (G.clusters_step hx hd ht).trans (mul_le_mul_of_nonneg_left ih (by positivity))

end Conflicts
end FTOD
