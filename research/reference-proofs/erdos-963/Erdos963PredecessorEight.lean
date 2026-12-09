import Erdos963EightAffineTotals
import Erdos963AffineResidue

namespace Erdos963.OrderedAffine

private theorem residue_sizes : ∀ m n : Fin 6,
    (-5+(m.val : ZMod 16))=(n.val : ZMod 16) → m=5 ∧ n=0 := by decide +kernel

private theorem forced_predecessor {r : ZMod 16} {z : ℤ} {D : Finset ℤ}
    (hu : IsUnit r) (hz : (z : ZMod 16)= -5*r) (hclass : ∀ x∈D, (x:ZMod 16)=r)
    (hs : D.card=5) (hd : IntegerAffineSet D)
    (bad : ¬AddDissociated (↑(insert z D) : Set ℤ)) : z= -∑ x ∈ D,x := by
  have ordinary := ordinary_of_affine_unit_class hu hclass (by omega) hd
  have shrink {U : Finset ℤ} (hU : U⊆insert z D) (hn : z∉U) : U⊆D := by
    intro x hx
    rcases Finset.mem_insert.mp (hU hx) with rfl|ht
    · exact (hn hx).elim
    · exact ht
  have modsum (K : Finset ℤ) (hK : K⊆D) :
      ((∑ x ∈ K,x : ℤ):ZMod 16)=(K.card : ZMod 16)*r := by
    push_cast
    calc
      (∑ x ∈ K,(x:ZMod 16)) = ∑ _x ∈ K,r := Finset.sum_congr rfl (fun x hx => hclass x (hK hx))
      _ = _ := by simp
  have orient (U V : Finset ℤ) (hU : U⊆insert z D) (hV : V⊆insert z D)
      (hzU : z∈U) (hzV : z∉V) (he : (∑x∈U,x)=∑x∈V,x) : z= -∑ x ∈ D,x := by
    let K := U.erase z
    have hK : K⊆D := shrink (Finset.erase_subset _ _ |>.trans hU) (Finset.notMem_erase _ _)
    have hVD := shrink hV hzV
    have eq : z+(∑x∈K,x)=∑x∈V,x := (Finset.add_sum_erase U (fun x => x) hzU).trans he
    have eqmod : (z:ZMod 16)+(K.card:ZMod 16)*r=(V.card:ZMod 16)*r := by
      rw [←modsum K hK,←modsum V hVD]
      simpa only [Int.cast_add] using congrArg (fun a : ℤ => (a:ZMod 16)) eq
    have coeff := hu.mul_right_cancel (show ((-5:ZMod 16)+K.card)*r=V.card*r by
      rw [add_mul,←hz]
      exact eqmod)
    have hk := Finset.card_le_card hK
    have hv := Finset.card_le_card hVD
    have small := residue_sizes ⟨K.card,by omega⟩ ⟨V.card,by omega⟩ coeff
    have k5 : K.card=5 := congrArg Fin.val small.1
    have v0 : V.card=0 := congrArg Fin.val small.2
    have kD := Finset.eq_of_subset_of_card_le hK (by omega)
    have vE := Finset.card_eq_zero.mp v0
    rw [kD,vE,Finset.sum_empty] at eq
    omega
  obtain ⟨U,V,hU,hV,hdis,hne,he⟩ := not_addDissociated_iff_exists_disjoint.mp bad
  by_cases h1 : z∈U
  · exact orient U V hU hV h1 (Finset.disjoint_left.mp hdis h1) he
  by_cases h2 : z∈V
  · exact orient V U hV hU h2 h1 he.symm
  exact (hne (ordinary (shrink hU h1) (shrink hV h2) he)).elim

/-- If a unit class modulo sixteen contains eight points, any predecessor
of residue negative five times its residue yields a dissociated six-set. -/
theorem predecessor_with_eight_gives_six {r : ZMod 16} {z : ℤ} {S : Finset ℤ}
    (hu : IsUnit r) (hz : (z:ZMod 16)= -5*r) (hc : ∀ x∈S,(x:ZMod 16)=r) (hs : 8≤S.card) :
    ∃ T ⊆ insert z S, T.card=6 ∧ AddDissociated (T : Set ℤ) := by
  have sep : z∉S := by
    intro h
    have heq : (-5:ZMod 16)*r=1*r := by rw [←hz,hc _ h,one_mul]
    have hbad := hu.mul_right_cancel heq
    exact (by decide : (-5:ZMod 16)≠1) hbad
  obtain ⟨A,hA,B,hB,ha,hb,had,hbd,ltot⟩ := eight_affine_five_different_totals S hs
  by_contra! no
  have bad (D : Finset ℤ) (hD : D⊆S) (hn : D.card=5) :
      ¬AddDissociated (↑(insert z D) : Set ℤ) := by
    apply no (insert z D) (Finset.insert_subset_insert z hD)
    rw [Finset.card_insert_of_notMem (fun h => sep (hD h)),hn]
  have p := forced_predecessor hu hz (fun x hx => hc x (hA hx)) ha had (bad A hA ha)
  have q := forced_predecessor hu hz (fun x hx => hc x (hB hx)) hb hbd (bad B hB hb)
  omega

#print axioms predecessor_with_eight_gives_six

end Erdos963.OrderedAffine
