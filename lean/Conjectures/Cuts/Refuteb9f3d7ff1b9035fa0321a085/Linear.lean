import Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085.Flux

noncomputable section
namespace KCSix.Design
open Finset
variable {F : Design} {p q i a b c A B : ℕ}

def exchange (X Y : Signal) : Signal := fun x => 2 * X x + Y x

lemma mixRead (X Y : Signal) (s : PtSet) :
    lin D s (exchange X Y) = 2 * (2 * raw s X + raw s Y) * (-1) + 2 * raw D X + raw D Y := by
  simp only [lin, exchange, raw, sum_add_distrib, ← mul_sum]
  ring

lemma exchGood {X Y : Signal}
    (nx : ∀ x, 0 ≤ X x) (ny : ∀ x, 0 ≤ Y x)
    (ad : a ∈ D) (bd : b ∈ D) (cd : c ∈ D) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : 0 < X a + Y a) (hb : 0 < X b + Y b) (hc : 0 < X c + Y c) :
    pos D (exchange X Y) := by
  refine ⟨fun x _ => by unfold exchange; linarith [nx x,ny x],?_⟩
  have sa : 0 < exchange X Y a := by unfold exchange; linarith [nx a]
  have sb : 0 < exchange X Y b := by unfold exchange; linarith [nx b]
  have sc : 0 < exchange X Y c := by unfold exchange; linarith [nx c]
  have sub : ({a,b,c} : PtSet) ⊆ D.filter fun x => 0 < exchange X Y x := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_filter,ad,bd,cd,sa,sb,sc,and_self]
  simpa [ab,ac,bc] using card_le_card sub

lemma onePerParent (lo : F.Lower) (g : F.Rules) (hi : i ∈ F.kids p) (hq : q ∈ P) (pq : p ≠ q)
    (ai : a ∈ F.r i) (bi : b ∈ F.r i) (aq : a ∈ F.r q) (bq : b ∈ F.r q) : a = b := by
  classical
  by_contra ab
  have hp := F.pc (F.ki hi)
  rw [hostOf hi] at hp
  obtain ⟨t,h⟩ := F.third hp hq pq (F.childSub hi ai) aq
  obtain ⟨u,v⟩ := F.third hp hq pq (F.childSub hi bi) bq
  obtain ⟨k,hk,c,ac,ek,bc,_,B,hB,na,bB,cB⟩ := h.continuePair lo g hi ai bi ab bq
  obtain ⟨_,_,_,_,_,_,_,A,hA,_,aA,_⟩ := v.continuePair lo g hi bi ai (Ne.symm ab) aq
  have ne : A ≠ B := fun e => na (e ▸ aA)
  have ha : F.active q A B a := ⟨aA,p,hp,pq,i,hi,ai,b,bi,bB⟩
  have hb : F.active q B A b := ⟨bB,p,hp,pq,i,hi,bi,a,ai,aA⟩
  have hc : F.active q B A c := ⟨cB,t,h.tm,h.qt.symm,k,hk,by simp [ek],a,by simp [ek],aA⟩
  have ad := F.sub q (pi hq) aq
  have bd := F.sub q (pi hq) bq
  have cd := F.sub q (pi hq) (F.childSub hB cB)
  let X := F.light q A B
  let Y := F.light q B A
  have nx : ∀ x, 0 ≤ X x := by intro x;unfold X light;split <;> simp
  have ny : ∀ x, 0 ≤ Y x := by intro x;unfold Y light;split <;> simp
  have xa : X a = 1 := by simp [X,light,ha]
  have ya : Y a = 0 := by
    have : ¬ F.active q B A a := fun e => na e.1
    simp [Y,light,this]
  have yb : Y b = 1 := by simp [Y,light,hb]
  have yc : Y c = 1 := by simp [Y,light,hc]
  have pa : 0 < X a + Y a := by linarith
  have pb : 0 < X b + Y b := by linarith [nx b]
  have pc : 0 < X c + Y c := by linarith [nx c]
  have good₁ := exchGood nx ny ad bd cd ab ac bc pa pb pc
  have good₂ := exchGood ny nx ad bd cd ab ac bc (by linarith) (by linarith) (by linarith)
  have eq := F.ok (F.r A) (mem_image_of_mem _ (ci (F.ki hA))) _ _ good₁ good₂
  obtain ⟨tot,rest⟩ := equal_light lo g hA hB hq ne
  have same : raw D X = raw D Y := tot
  have test : ∀ U ∈ (I.image F.r).erase (F.r A),
      (lin D (id U) (exchange X Y))^2 = (lin D (id U) (exchange Y X))^2 := by
    intro U hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_erase.mp hu).2
    have ja : j ≠ A := fun e => (mem_erase.mp hu).1 (congrArg F.r e)
    rw [id_eq,mixRead,mixRead,same]
    by_cases jb : j = B
    · subst j
      have bx : raw (F.r B) X = 0 := light_off hA hB ne.symm
      have by' : raw (F.r B) Y = raw D Y := light_side (F.sub B (ci (F.ki hB))) (Subset.refl _)
      rw [bx,by']
      ring
    have r : raw (F.r j) X = raw (F.r j) Y := rest _ hj ja jb
    rw [r]
  have contra := eq test a ad
  unfold exchange at contra
  linarith

end KCSix.Design
end
