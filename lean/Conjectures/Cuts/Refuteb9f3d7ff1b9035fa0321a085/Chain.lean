import Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085.Cross

noncomputable section
namespace KCSix.Design
open Finset
variable {F : Design} {p q t i j k a b c A B : ℕ}

lemma Hub.continuePair (h : Hub F a p q t) (lo : F.Lower) (g : F.Rules)
    (hi : i ∈ F.kids p) (ai : a ∈ F.r i) (bi : b ∈ F.r i) (ab : a ≠ b) (bq : b ∈ F.r q) :
    ∃ k ∈ F.kids t, ∃ c, a ≠ c ∧ F.r k = {a,c} ∧ b ≠ c ∧
      F.r i = {a,b} ∧ Both F q a b c := by
  obtain ⟨k,hk,ak⟩ := h.nextKid lo g hi ai bi ab bq
  obtain ⟨c,ck,ac⟩ := twoPick a (F.sizes (F.ki hk)).1
  have bc : b ≠ c := fun e => ab (h.flip.turn.only lo hi hk ai ak bi (e.symm ▸ ck))
  have cr := h.across lo hi hk ai ak bi ck ab ac bq
  obtain ⟨j,hj,na,bj,cj⟩ := cr
  have cq := F.childSub hj cj
  have back := h.turn.flip
  have small₁ := h.small lo g hi ai bi ab bq
  have small₂ := back.small lo g hk ak ck ac cq
  have ei : F.r i = {a,b} := by
    apply Subset.antisymm _ (by simp only [insert_subset_iff,singleton_subset_iff,ai,bi,and_self])
    intro x xi
    by_cases ax : a = x
    · simp [ax]
    obtain ⟨l,hl,_,_,xl⟩ := back.across lo hk hi ak ai ck xi ac ax cq
    exact small₁ (mem_inter.mpr ⟨xi,F.childSub hl xl⟩)
  have ek : F.r k = {a,c} := by
    apply Subset.antisymm _ (by simp only [insert_subset_iff,singleton_subset_iff,ak,ck,and_self])
    intro x xk
    by_cases ax : a = x
    · simp [ax]
    obtain ⟨l,hl,_,_,xl⟩ := h.across lo hi hk ai ak bi xk ab ax bq
    exact small₂ (mem_inter.mpr ⟨xk,F.childSub hl xl⟩)
  exact ⟨k,hk,c,ac,ek,bc,ei,j,hj,na,bj,cj⟩

def active (F : Design) (q A B a : ℕ) : Prop :=
  a ∈ F.r A ∧ ∃ p ∈ P, p ≠ q ∧ ∃ i ∈ F.kids p, a ∈ F.r i ∧ ∃ b ∈ F.r i, b ∈ F.r B

lemma hotNo (ha : F.active q A B a) (hA : A ∈ F.kids q) (hB : B ∈ F.kids q)
    (ne : A ≠ B) : a ∉ F.r B :=
  fun nb => ne (F.uniq hA hB ha.1 nb)

lemma hotRow (lo : F.Lower) (g : F.Rules)
    (hA : A ∈ F.kids q) (hB : B ∈ F.kids q) (hq : q ∈ P) (ne : A ≠ B)
    (ha : F.active q A B a) (hp : p ∈ P) (pq : p ≠ q) (ap : a ∈ F.r p) :
    ∃ i ∈ F.kids p, ∃ b, a ≠ b ∧ F.r i = {a,b} ∧ F.active q B A b := by
  have nb := hotNo ha hA hB ne
  obtain ⟨aA,r,hr,rq,j,hj,aj,b,bj,bB⟩ := ha
  have ab : a ≠ b := fun eq => nb (eq.symm ▸ bB)
  obtain ⟨s,h⟩ := F.third hr hq rq (F.childSub hj aj) (F.childSub hA aA)
  obtain ⟨k,hk,c,ac,ek,_,ej,l,hl,_,bl,cl⟩ :=
    h.continuePair lo g hj aj bj ab (F.childSub hB bB)
  rcases h.limit hp ap with rfl|e|rfl
  · exact ⟨j,hj,b,ab,ej,bB,p,hp,pq,j,hj,bj,a,aj,aA⟩
  · exact (pq e).elim
  · exact ⟨k,hk,c,ac,ek,F.linked hl bl cl B hB bB,p,hp,pq,k,hk,
      by simp [ek],a,by simp [ek],aA⟩

lemma hotChild (lo : F.Lower) (g : F.Rules)
    (hA : A ∈ F.kids q) (hB : B ∈ F.kids q) (hq : q ∈ P) (ne : A ≠ B)
    (ha : F.active q A B a) (hp : p ∈ P) (pq : p ≠ q) (hi : i ∈ F.kids p)
    (ai : a ∈ F.r i) :
    ∃ b, a ≠ b ∧ F.r i = {a,b} ∧ F.active q B A b := by
  obtain ⟨j,hj,b,ab,ej,hb⟩ := hotRow lo g hA hB hq ne ha hp pq (F.childSub hi ai)
  exact ⟨b,ab,(congrArg F.r (F.uniq hi hj ai (by simp [ej]))).trans ej,hb⟩

end KCSix.Design
end
