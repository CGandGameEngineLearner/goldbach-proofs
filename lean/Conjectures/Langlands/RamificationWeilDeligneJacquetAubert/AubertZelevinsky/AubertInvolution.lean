
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.GrothendieckParabolic

/-! Sum the geometric lemma by Weyl element. The first Boolean
cancellation leaves the relative longest element. The second one
inverts the alternating sum of induction and restriction. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

namespace DualitySystem
open Finset
open scoped Classical
variable {S W : Type*} [Group W] [Fintype S] [Fintype W]
  {A : Weyl S W} {K : Finset S → Type*} [∀ I, AddCommGroup (K I)]
variable (P : DualitySystem A K)

def term (x : W) (I J : Finset S) (v : K I) : K univ :=
  P.ind (A.cut x J I) univ
    (P.tr x (A.cut x⁻¹ I J) (A.cut x J I) (P.res (A.cut x⁻¹ I J) I v))

lemma regroup (I : Finset S) (v : K I) :
    P.D univ (P.ind I univ v) =
      ∑ x : W, if A.Min I x⁻¹ then
        ∑ J ∈ (A.asc x).powerset, (-1 : ℤ)^J.card • P.term x I J v else 0 := by
  rw [D_apply, powerset_univ]
  have inner (J : Finset S) : (-1 : ℤ)^J.card • P.ind J univ (P.res J univ (P.ind I univ v)) =
      ∑ x : W, if A.Rep J I x then (-1 : ℤ)^J.card • P.term x I J v else 0 := by
    rw [P.geometric, map_sum, smul_sum, ← sum_filter]
    exact sum_congr rfl fun x _ => by
      rw [P.ind_trans (A.cut_sub x J I) (subset_univ _)]
      rfl
  simp_rw [inner]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have e : (A.asc x).powerset = univ.filter (fun J => A.Min J x) := by
    ext J
    simp only [mem_powerset, mem_filter, mem_univ, true_and, Finset.subset_iff, Weyl.mem_asc]
    rfl
  rw [e,sum_filter]
  by_cases h : A.Min I x⁻¹ <;> simp [Weyl.Rep,h]

lemma cancel_nonextreme {x : W} {I : Finset S} (hm : A.Min I x⁻¹) (ne : x ≠ A.twist I)
    (v : K I) : (∑ J ∈ (A.asc x).powerset, (-1 : ℤ)^J.card • P.term x I J v) = 0 := by
  obtain ⟨j,hj,hfree⟩ := A.free_coordinate hm ne
  apply toggle hj
  intro J
  have e : A.cut x (insert j J) I = A.cut x J I := by
    ext k
    by_cases eq : k = j
    · simp [eq,hfree]
    simp [eq]
  have e' : A.cut x⁻¹ I (insert j J) = A.cut x⁻¹ I J := by
    ext i
    simp only [Weyl.mem_cut, Weyl.invert_match, mem_insert]
    refine and_congr_right fun hi => ⟨?_,?_⟩
    · rintro ⟨k,rfl|hk,he⟩
      · exact (hfree ⟨i,hi,he⟩).elim
      exact ⟨k,hk,he⟩
    rintro ⟨k,hk,he⟩
    exact ⟨k,Or.inr hk,he⟩
  rw [term, e, e']
  rfl

lemma surviving_sum {x : W} {I L : Finset S} (h : A.Sends x I L) (v : K I) :
    (∑ J ∈ L.powerset, (-1 : ℤ)^J.card • P.term x I J v) =
      P.ind L univ (P.tr x I L (P.D I v)) := by
  rw [D_apply, map_sum, map_sum]
  symm
  refine sum_bij' (fun H _ => A.cut x L H) (fun J _ => A.cut x⁻¹ I J)
    (fun H _ => mem_powerset.mpr (A.cut_sub _ _ _))
    (fun J _ => mem_powerset.mpr (A.cut_sub _ _ _))
    (fun H hH => A.cut_back h (mem_powerset.mp hH))
    (fun J hJ => by simpa only [inv_inv] using A.cut_back (A.sends_symm h) (mem_powerset.mp hJ)) ?_
  intro H hH
  have sub := mem_powerset.mp hH
  have sub' := A.cut_sub x L H
  have e : A.cut x (A.cut x L H) I = A.cut x L H := by
    ext j
    refine ⟨fun hj => (A.mem_cut.mp hj).1, fun hj => ?_⟩
    obtain ⟨_,i,hi,g⟩ := A.mem_cut.mp hj
    exact A.mem_cut.mpr ⟨hj,i,sub hi,g⟩
  rw [map_smul, map_smul, P.tr_ind h sub, P.ind_trans sub' (subset_univ _),
    A.sends_card (A.sends_sub h sub), term, e, A.cut_back h sub]

/-- Intertwining with the relative longest element, without Weyl invariance. -/
theorem intertwine_twisted (I : Finset S) (v : K I) :
    P.D univ (P.ind I univ v) =
      P.ind (A.cut A.longest univ I) univ
        (P.tr (A.longest * A.longestIn I) I (A.cut A.longest univ I) (P.D I v)) := by
  rw [P.regroup, sum_eq_single (A.twist I)]
  · rw [ite_eq_left (A.split I).1, A.extreme, ← A.twist_eq, P.surviving_sum (A.twist_sends I)]
  · intro x _ ne
    split
    · exact P.cancel_nonextreme ‹_› ne v
    · rfl
  · simp

theorem intertwine_self {I : Finset S} (h : A.cut A.longest univ I = I) (v : K I) :
    P.D univ (P.ind I univ v) =
      P.ind I univ (P.tr (A.longest * A.longestIn I) I I (P.D I v)) := by
  rw [P.intertwine_twisted,h]

theorem intertwine (inv : P.Invariant) (I : Finset S) (v : K I) :
    P.D univ (P.ind I univ v) = P.ind I univ (P.D I v) := by
  rw [P.intertwine_twisted, ← A.twist_eq, inv (A.twist_sends I)]

theorem square_apply (inv : P.Invariant) (v : K univ) :
    P.D univ (P.D univ v) = v := by
  have inner (I : Finset S) : P.D univ (P.ind I univ (P.res I univ v)) =
      ∑ H ∈ I.powerset, (-1 : ℤ)^H.card • P.ind H univ (P.res H univ v) := by
    rw [P.intertwine inv, D_apply, map_sum]
    refine sum_congr rfl fun H hH => ?_
    have h := mem_powerset.mp hH
    rw [map_smul, P.res_trans h (subset_univ _), P.ind_trans h (subset_univ _)]
  conv_lhs => arg 2; rw [D_apply, powerset_univ]
  rw [map_sum]
  simp_rw [map_smul, inner]
  rw [mobius (fun H => P.ind H univ (P.res H univ v)), P.res_id, P.ind_id]

theorem involution (inv : P.Invariant) :
    (P.D univ).comp (P.D univ) = LinearMap.id := by
  ext v
  exact P.square_apply inv v

theorem trivial_to_steinberg (one : ∀ I, K I)
    (h : ∀ I, P.res I univ (one univ) = one I) :
    P.D univ (one univ) = (-1 : ℤ)^(univ : Finset S).card • P.steinberg one := by
  rw [D_apply, powerset_univ, steinberg, smul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [h, show (univ : Finset S).card = I.card + ((univ : Finset S).card - I.card) from
    (Nat.add_sub_of_le (card_le_univ I)).symm, Nat.add_sub_cancel_left, pow_add, mul_smul,
    sign_twice]

theorem steinberg_to_trivial (inv : P.Invariant) (one : ∀ I, K I)
    (h : ∀ I, P.res I univ (one univ) = one I) :
    P.D univ (P.steinberg one) = (-1 : ℤ)^(univ : Finset S).card • one univ := by
  have e := P.square_apply inv (one univ)
  rw [P.trivial_to_steinberg one h, map_smul] at e
  rw [← e, sign_twice]

end DualitySystem
end LFInfra.AubertZelevinsky
