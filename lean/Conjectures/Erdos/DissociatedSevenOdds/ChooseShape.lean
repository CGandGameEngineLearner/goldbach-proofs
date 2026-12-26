import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.ChooseW

/-! A bad target with five distinct centered magnitudes forces a unique
progression of magnitudes. -/

namespace SevenOdd
open Finset

def hBound (n : ℕ) : ℕ :=
  if n = 6 then 6 else if n = 7 then 3 else if n = 8 then 1 else 0

namespace Shape

variable {S P A B M N : ZS} {w h a b c d e : ℤ}

lemma forced_sum (hb : Bad S w h) (hs : P ⊆ S) (hn : P.card = 4)
    (hm : magnitudes P w = M) (hc : M.card = 4) (hf : NoSignedFour M) :
    P.sum id = h := by
  obtain ⟨bp,no⟩ := bf_avoidW_of_magnitudes (hn.le.trans (by decide))
    (w := w) (by rw [hm,hc,hn]) (hm.symm ▸ hf)
  exact (hb P hs hn bp).resolve_left no

private lemma same_four (hp : P.card = 5)
    (ha : A ⊆ P) (na : A.card = 4) (hb : B ⊆ P) (nb : B.card = 4)
    (he : A.sum id = B.sum id) : A = B := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (P \ A).card = 1 by
    rw [card_sdiff_of_subset ha,hp,na])
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (P \ B).card = 1 by
    rw [card_sdiff_of_subset hb,hp,nb])
  have eq : (P \ A).sum id + A.sum id = (P \ B).sum id + B.sum id :=
    (sum_sdiff ha).trans (sum_sdiff hb).symm
  rw [he,hx,hy,sum_singleton,sum_singleton,id_eq,id_eq] at eq
  have h : P \ A = P \ B := by rw [hx,hy,add_right_cancel eq]
  exact (Finset.sdiff_sdiff_eq_self ha).symm.trans
    ((congrArg (fun R => P \ R) h).trans (Finset.sdiff_sdiff_eq_self hb))

/-- Any two unobstructed magnitude quartets inside the same five give
selected fours of the forced total. They therefore coincide. -/
private lemma unique (hb : Bad S w h) (hs : M ⊆ magnitudes S w) (nm : M.card = 5)
    (ha : A ⊆ M) (na : A.card = 4) (fa : NoSignedFour A)
    (hb' : B ⊆ M) (nb : B.card = 4) (fb : NoSignedFour B) : A = B := by
  obtain ⟨P,hP,eq,np⟩ := pick_magnitudes hs
  obtain ⟨Q,hQ,eqQ,nQ⟩ := pick_magnitudes (w := w) (S := P) (M := A) (by rw [eq]; exact ha)
  obtain ⟨R,hR,eqR,nR⟩ := pick_magnitudes (w := w) (S := P) (M := B) (by rw [eq]; exact hb')
  have qs := forced_sum hb (hQ.trans hP) (nQ.trans na) eqQ na fa
  have rs := forced_sum hb (hR.trans hP) (nR.trans nb) eqR nb fb
  have same := same_four (np.trans nm) hQ (nQ.trans na) hR (nR.trans nb) (qs.trans rs.symm)
  exact eqQ.symm.trans ((congrArg (fun T => magnitudes T w) same).trans eqR)

private lemma ordered (hb : Bad S w h)
    (ha : a ∈ magnitudes S w) (hb' : b ∈ magnitudes S w) (hc : c ∈ magnitudes S w)
    (hd : d ∈ magnitudes S w) (he : e ∈ magnitudes S w)
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) :
    0 < a ∧ b = 3*a ∧ c = 5*a ∧ d = 7*a ∧ e = 9*a := by
  let F : ZS := {a,b,c,d,e}
  have hf : F ⊆ magnitudes S w := insert_subset ha (Choose.four_subset hb' hc hd he)
  have nf : F.card = 5 := by
    unfold F
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      Choose.four_card bc cd de]
  have af : a ∈ F := by simp [F]
  have bf : b ∈ F := by simp [F]
  have cf : c ∈ F := by simp [F]
  have df : d ∈ F := by simp [F]
  have ef : e ∈ F := by simp [F]
  have clean : ∃ R ⊆ F, R.card = 4 ∧ NoSignedFour R ∧ (a ∉ R ∨ b ∉ R) := by
    by_cases hz : a = |c+d-e|
    · refine ⟨{b,c,d,e}, Choose.four_subset bf cf df ef, Choose.four_card bc cd de,
        noSignedFour_quad bc cd de (by omega), Or.inl ?_⟩
      simp only [mem_insert,mem_singleton]
      omega
    · refine ⟨{a,c,d,e}, Choose.four_subset af cf df ef, Choose.four_card (ab.trans bc) cd de,
        noSignedFour_quad (ab.trans bc) cd de hz, Or.inr ?_⟩
      simp only [mem_insert,mem_singleton]
      omega
  obtain ⟨R,hR,nR,fR,no⟩ := clean
  have forced {i j : ℤ} (hi : i ∈ F) (hj : j ∈ F) (bi : b < i) (ij : i < j) :
      a = |b+i-j| := by
    by_contra hne
    have eq := unique hb hf nf (Choose.four_subset af bf hi hj)
      (Choose.four_card ab bi ij) (noSignedFour_quad ab bi ij hne) hR nR fR
    rw [← eq] at no
    simp at no
  have last : a = |c+d-e| ∨ b = |c+d-e| := by
    by_contra! hn
    have eq := unique hb hf nf (Choose.four_subset af cf df ef)
      (Choose.four_card (ab.trans bc) cd de) (noSignedFour_quad (ab.trans bc) cd de hn.1)
      (Choose.four_subset bf cf df ef) (Choose.four_card bc cd de)
      (noSignedFour_quad bc cd de hn.2)
    have hm : a ∈ ({b,c,d,e} : ZS) := eq ▸ mem_insert_self a _
    simp only [mem_insert,mem_singleton] at hm
    omega
  have h₁ := forced cf df bc cd
  have h₂ := forced cf ef bc (cd.trans de)
  have h₃ := forced df ef (bc.trans cd) de
  have s₁ := abs_choice (b+c-d)
  have s₂ := abs_choice (b+c-e)
  have s₃ := abs_choice (b+d-e)
  have s₄ := abs_choice (c+d-e)
  have nn := abs_nonneg (b+c-d)
  omega

theorem progression (hb : Bad S w h) (hn : 5 ≤ (magnitudes S w).card) :
    ∃ r : ℤ, 0 < r ∧ magnitudes S w = {r,3*r,5*r,7*r,9*r} := by
  have small : (magnitudes S w).card < 6 := by
    by_contra! big
    obtain ⟨P,hP,hc⟩ := exists_subset_card_eq big
    let f := P.orderEmbOfFin hc
    have m (i : Fin 6) : f i ∈ magnitudes S w := hP (P.orderEmbOfFin_mem hc i)
    have l : StrictMono f := f.strictMono
    have h₁ := ordered hb (m 0) (m 1) (m 2) (m 3) (m 4)
      (l (by decide)) (l (by decide)) (l (by decide)) (l (by decide))
    have h₂ := ordered hb (m 0) (m 1) (m 2) (m 3) (m 5)
      (l (by decide)) (l (by decide)) (l (by decide)) (l (by decide))
    exact (l (by decide : (4 : Fin 6) < 5)).ne (h₁.2.2.2.2.trans h₂.2.2.2.2.symm)
  obtain ⟨i,hi,j,hj,k,hk,l,hl,m,hm,ij,jk,kl,lm⟩ := Choose.five hn
  obtain ⟨pos,rfl,rfl,rfl,rfl⟩ := ordered hb hi hj hk hl hm ij jk kl lm
  refine ⟨i,pos, (eq_of_subset_of_card_le (insert_subset hi (Choose.four_subset hj hk hl hm)) ?_).symm⟩
  rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
    Choose.four_card jk kl lm]
  exact Nat.le_of_lt_succ small

end Shape
end SevenOdd
