import Conjectures.TriangleLogSaving.Lp06.Join
import Conjectures.TriangleLogSaving.Lp06.Store
open Finset
namespace BandProof

namespace Reserve

theorem sum_stones {b : Bool} {X : Finset ℕ} (h : ∀ i ∈ X, stone b i) :
    X ⊆ A ∧ G X = (if b then 2 else 3) * X.card ∧
    score X = (if b then -7 else 3) * (X.card : ℤ) := by
  induction X using Finset.induction_on with
  | empty => simp [G,rough,score,rows]
  | @insert i X hn ih =>
    have z := h i (mem_insert_self _ _)
    have isub : {i} ⊆ A := singleton_subset_iff.mpr z.1
    obtain ⟨s,g,m⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    have dis : Disjoint {i} X := disjoint_singleton_left.mpr hn
    rw [← singleton_union]
    refine ⟨union_subset isub s,?_,?_⟩
    · rw [gAdd isub s dis,card_union_of_disjoint dis,card_singleton,z.2.1,g]
      split_ifs <;> omega
    · rw [mAdd isub s dis,m,card_union_of_disjoint dis,card_singleton,
        score,z.2.2,z.2.1,card_singleton]
      split_ifs <;> omega

theorem padding {Z : Finset ℕ} (hZ : Z.card ≤ 4400)
    (m n : ℕ) (hm : m ≤ 36000) (hn : n ≤ 3000) :
    ∃ L : Finset ℕ, L ⊆ A ∧ Disjoint Z L ∧ G L = 3*m+2*n ∧
      score L = 3*(m : ℤ)-7*n := by
  obtain ⟨B,hB,g⟩ := stockPure
  obtain ⟨C,hC,f⟩ := stockPair
  have mb : m ≤ (B \ Z).card := le_trans (by omega) (le_card_sdiff Z B)
  have nc : n ≤ (C \ Z).card := le_trans (by omega) (le_card_sdiff Z C)
  obtain ⟨X,hX,r⟩ := exists_subset_card_eq mb
  obtain ⟨Y,hY,t⟩ := exists_subset_card_eq nc
  have pure : ∀ i ∈ X, stone false i := fun i hi => g i (mem_sdiff.mp (hX hi)).1
  have pair : ∀ i ∈ Y, stone true i := fun i hi => f i (mem_sdiff.mp (hY hi)).1
  have xy : Disjoint X Y := by
    refine disjoint_left.mpr ?_
    intro i hx hy
    have a : G {i} = 3 := (pure i hx).2.1
    have b : G {i} = 2 := (pair i hy).2.1
    omega
  obtain ⟨sx,gx,mx⟩ := sum_stones pure
  obtain ⟨sy,gy,my⟩ := sum_stones pair
  refine ⟨X ∪ Y,union_subset sx sy,?_,?_,?_⟩
  · exact disjoint_union_right.mpr ⟨disjoint_left.mpr fun _ z h => (mem_sdiff.mp (hX h)).2 z,
      disjoint_left.mpr fun _ z h => (mem_sdiff.mp (hY h)).2 z⟩
  · rw [gAdd sx sy xy,gx,gy,r,t]
    rfl
  · rw [mAdd sx sy xy,mx,my,r,t]
    simp only [Bool.false_eq_true,↓reduceIte]
    ring
end Reserve

theorem scaleCount {b g : ℕ} (hb : b ≤ 6000) (hg : g ∈ Icc 7000 100000) :
    ∃ m n : ℕ, m ≤ 36000 ∧ n ≤ 3000 ∧ b+3*m+2*n = g := by
  rw [mem_Icc] at hg
  let n := (2 * (g-b)) % 3
  refine ⟨(g-b-2*n)/3,n,?_,?_,?_⟩ <;> unfold n <;> omega

theorem scaleScore {s : ℤ} (h : |s| ≤ 8000) :
    ∃ m n : ℕ, m ≤ 36000 ∧ n ≤ 3000 ∧
      -3 ≤ s+3*(m : ℤ)-7*n ∧ s+3*(m : ℤ)-7*n < 0 := by
  rw [abs_le] at h
  let n := s.toNat/7+1
  refine ⟨(7*(n:ℤ)-s-1).toNat/3,n,?_,?_,?_,?_⟩ <;> unfold n <;> omega

theorem padded {U : Fin 14 → Finset ℕ} {X Y : Finset ℕ}
    (h : respects U X Y) (sz : (X ∪ Y).card ≤ 4400)
    (m n : ℕ) (hm : m ≤ 36000) (hn : n ≤ 3000) :
    ∃ S T, respects U S T ∧ G S = G X + 3*m + 2*n ∧ G T = G Y + 3*m + 2*n ∧
      score S = score X + 3*(m:ℤ)-7*n ∧ score T = score Y + 3*(m:ℤ)-7*n := by
  obtain ⟨sx,sy,eq,tp⟩ := h
  obtain ⟨L,sl,d,r,t⟩ := Reserve.padding sz m n hm hn
  rw [disjoint_union_left] at d
  refine ⟨X ∪ L,Y ∪ L,⟨union_subset sx sl,union_subset sy sl,
    sameAdd sx sy sl sl d.1 d.2 eq (fun _ _ => rfl),?_⟩,?_,?_,?_,?_⟩
  · intro i
    rw [intersectAdd X L _ d.1,intersectAdd Y L _ d.2]
    have c := tp i
    omega
  · rw [gAdd sx sl d.1,r,Nat.add_assoc]
  · rw [gAdd sy sl d.2,r,Nat.add_assoc]
  · rw [mAdd sx sl d.1,t]
    omega
  · rw [mAdd sy sl d.2,t]
    omega

theorem solve (U : Fin 14 → Finset ℕ) (h : candidate U) :
    (∃ S T, respects U S T ∧ 0 ≤ score S ∧ score T < 0 ∧
      (G S = G T+1 ∨ G S = G T+2)) ∧
    ∃ d ∈ Icc 1 2, ∀ g ∈ Icc 7000 100000, ∃ S T, respects U S T ∧ G S = g+d ∧ G T = g := by
  obtain ⟨d,X,Y,hd,hp,hs,eg,hy,em,hm⟩ := h
  constructor
  · obtain ⟨m,n,u,v,a,b⟩ := scaleScore hm
    obtain ⟨S,T,r,x,y,s,t⟩ := padded hp hs m n u v
    exact ⟨S,T,r,by omega,by omega,by omega⟩
  · refine ⟨d,mem_Icc.mpr (by omega),?_⟩
    intro g hg
    obtain ⟨m,n,u,v,f⟩ := scaleCount hy hg
    obtain ⟨S,T,r,x,y,_,_⟩ := padded hp hs m n u v
    exact ⟨S,T,r,by omega,by omega⟩

end BandProof
