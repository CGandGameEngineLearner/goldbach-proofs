import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.Choose

/-! Select five points avoiding one prescribed value of W from nine
distinct centered magnitudes. -/

namespace SevenOdd
open Finset

def magnitudes (S : ZS) (w : ℤ) : ZS :=
  S.image (fun x => |2*x-w|)

/-- With strictly ordered magnitudes a signed zero on four entries
determines the smallest one from the other three. -/
def NoSignedFour (M : ZS) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ∀ d ∈ M, a < b → b < c → c < d → a ≠ |b+c-d|

variable {S P Q A B M N : ZS} {w a b c d : ℤ}

theorem NoSignedFour.mono (h : NoSignedFour M) (hs : N ⊆ M) : NoSignedFour N :=
  fun i hi j hj k hk l hl => h i (hs hi) j (hs hj) k (hs hk) l (hs hl)

theorem noSignedFour_quad (ab : a < b) (bc : b < c) (cd : c < d)
    (hne : a ≠ |b+c-d|) : NoSignedFour {a,b,c,d} := by
  intro i hi j hj k hk l hl ij jk kl
  simp only [mem_insert, mem_singleton] at hi hj hk hl
  have h : i = a ∧ j = b ∧ k = c ∧ l = d := by omega
  rwa [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem magnitudes_mono (h : P ⊆ S) : magnitudes P w ⊆ magnitudes S w :=
  image_mono _ h

/-- Pick exactly one point of each requested magnitude. -/
theorem pick_magnitudes (h : M ⊆ magnitudes S w) :
    ∃ P ⊆ S, magnitudes P w = M ∧ P.card = M.card := by
  have hex : ∀ m ∈ M, ∃ x ∈ S, |2*x-w| = m := fun m hm => mem_image.mp (h hm)
  choose! g hg he using hex
  have hi : Set.InjOn g ↑M := by
    intro m hm n hn hmn
    exact (he m hm).symm.trans ((congrArg (fun x : ℤ => |2*x-w|) hmn).trans (he n hn))
  refine ⟨M.image g, ?_, ?_, card_image_of_injOn hi⟩
  · intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    exact hg m hm
  · rw [magnitudes, image_image]
    exact (image_congr (g := id) (fun m hm => he m hm)).trans image_id

namespace Choose

private lemma signed_smallest {r s t u : ℤ}
    (hrs : |r| < |s|) (hst : |s| < |t|) (htu : |t| < |u|) (hz : r+s+t+u = 0) :
    |r| = abs (|s| + |t| - |u|) := by
  apply abs_eq_abs.mpr
  have hs := abs_choice s
  have ht := abs_choice t
  have hu := abs_choice u
  have hr := abs_nonneg r
  have hr' := abs_choice r
  omega

private lemma four_signed_nonzero (hc : Q.card = 4)
    (hm : (magnitudes Q w).card = Q.card) (hf : NoSignedFour (magnitudes Q w))
    (f : ℤ → ℤ) (he : ∀ x ∈ Q, |f x| = |2*x-w|) :
    Q.sum f ≠ 0 := by
  intro hz
  obtain ⟨a,ha,b,hb,c,hc',d,hd,ab,bc,cd⟩ :=
    four (show 4 ≤ (magnitudes Q w).card by omega)
  have hne := hf a ha b hb c hc' d hd ab bc cd
  have rep : ∀ u ∈ magnitudes Q w, ∃ x ∈ Q, |f x| = u := by
    intro u hu
    obtain ⟨x,hx,e⟩ := mem_image.mp hu
    exact ⟨x,hx,(he x hx).trans e⟩
  obtain ⟨i,hi,rfl⟩ := rep a ha
  obtain ⟨j,hj,rfl⟩ := rep b hb
  obtain ⟨k,hk,rfl⟩ := rep c hc'
  obtain ⟨l,hl,rfl⟩ := rep d hd
  have dif {x y : ℤ} (h : |f x| < |f y|) : x ≠ y :=
    fun e => h.ne (congrArg (fun z => |f z|) e)
  have hij := dif ab
  have hik := dif (ab.trans bc)
  have hil := dif ((ab.trans bc).trans cd)
  have hjk := dif bc
  have hjl := dif (bc.trans cd)
  have hkl := dif cd
  have hn : ({i,j,k,l} : ZS).card = 4 :=
    card_eq_four.mpr ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩
  have hQ := eq_of_subset_of_card_le (four_subset hi hj hk hl) (hc.trans hn.symm).le
  rw [← hQ, sum_insert (by simp [hij,hik,hil]), sum_insert (by simp [hjk,hjl]),
    sum_pair hkl] at hz
  exact hne (signed_smallest ab bc cd (by omega))

private lemma centered_sum (S : ZS) (w : ℤ) :
    (∑ x ∈ S, (2*x-w)) = 2*S.sum id - (S.card : ℤ)*w := by
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rfl

private lemma partition_impossible (hi : (magnitudes P w).card = P.card)
    (hf : NoSignedFour (magnitudes P w))
    (ha : A ⊆ P) (hb : B ⊆ P) (hd : Disjoint A B) (hn : A.card+B.card = 4)
    (he : 2*A.sum id - (A.card : ℤ)*w = 2*B.sum id - (B.card : ℤ)*w) : False := by
  have hs := union_subset ha hb
  have hi' : Set.InjOn (fun x : ℤ => |2*x-w|) ↑P := card_image_iff.mp hi
  let f := fun x : ℤ => if x ∈ A then 2*x-w else -(2*x-w)
  have habs (x : ℤ) (_ : x ∈ A ∪ B) : |f x| = |2*x-w| := by
    by_cases hx : x ∈ A
    · unfold f
      rw [ite_eq_left hx]
    · unfold f
      rw [ite_eq_right hx, abs_neg]
  apply four_signed_nonzero ((card_union_of_disjoint hd).trans hn)
    (card_image_of_injOn (hi'.mono (coe_subset.mpr hs)))
    (hf.mono (magnitudes_mono hs)) f habs
  have hA : A.sum f = ∑ x ∈ A, (2*x-w) :=
    sum_congr rfl fun x hx => ite_eq_left hx
  have hB : B.sum f = ∑ x ∈ B, -(2*x-w) :=
    sum_congr rfl fun x hx => ite_eq_right (fun hx' => disjoint_left.mp hd hx' hx)
  rw [sum_union hd, hA, hB, sum_neg_distrib, centered_sum, centered_sum, he, add_neg_cancel]

end Choose

/-- Neither a balance nor a signed expression attaining w can occur
when all magnitudes are different and no four have a signed zero. -/
theorem bf_avoidW_of_magnitudes (hn : P.card ≤ 5)
    (hi : (magnitudes P w).card = P.card) (hf : NoSignedFour (magnitudes P w)) :
    BF P ∧ w ∉ W P := by
  constructor
  · by_contra h
    obtain ⟨A,ha,B,hb,hd,hA,hB,he⟩ := (not_bf_iff_disjoint_pairs hn).mp h
    exact Choose.partition_impossible hi hf ha hb hd (by omega) (by rw [he,hA,hB])
  · intro h
    rcases mem_W.mp h with h | h
    · obtain ⟨x,hx,y,hy,xy,he⟩ := mem_sums_two.mp h
      have hi' : Set.InjOn (fun z : ℤ => |2*z-w|) ↑P := card_image_iff.mp hi
      exact xy.ne (hi' hx hy (abs_eq_abs.mpr (Or.inr (by omega))))
    · obtain ⟨Q,hQ,hc,z,hz,he⟩ := mem_minusTwice.mp h
      refine Choose.partition_impossible hi hf ((erase_subset z Q).trans hQ)
        (singleton_subset_iff.mpr (hQ hz))
        (disjoint_singleton_right.mpr (notMem_erase _ _)) ?_ ?_
      · rw [card_erase_of_mem hz,hc,card_singleton]
      · rw [card_erase_of_mem hz,hc,card_singleton,sum_singleton,id_eq]
        have hs : (Q.erase z).sum id + z = Q.sum id := sum_erase_add Q id hz
        change 2*(Q.erase z).sum id - 3*w = 2*z - 1*w
        omega

namespace Choose

private lemma top {n : ℕ} (h : n+1 ≤ M.card) :
    ∃ x ∈ M, ∃ N ⊆ M, n ≤ N.card ∧ ∀ y ∈ N, y < x := by
  have hm : M.Nonempty := card_pos.mp (by omega)
  let x := M.max' hm
  have hx : x ∈ M := M.max'_mem hm
  refine ⟨x,hx,M.erase x,erase_subset _ _,?_,?_⟩
  · rw [card_erase_of_mem hx]
    omega
  · intro y hy
    exact lt_of_le_of_ne (M.le_max' y (mem_erase.mp hy).2) (mem_erase.mp hy).1

private lemma clean_of_erasures (hn : 5 ≤ M.card) (h : ∀ m ∈ M, NoSignedFour (M.erase m)) :
    NoSignedFour M := by
  intro i hi j hj k hk l hl ij jk kl
  have hcard : ({i,j,k,l} : ZS).card < M.card := by
    rw [four_card ij jk kl]
    exact hn
  obtain ⟨m,hm,hout⟩ := exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_insert, mem_singleton, not_or] at hout
  exact h m hm i (mem_erase.mpr ⟨Ne.symm hout.1,hi⟩) j (mem_erase.mpr ⟨Ne.symm hout.2.1,hj⟩)
    k (mem_erase.mpr ⟨Ne.symm hout.2.2.1,hk⟩) l (mem_erase.mpr ⟨Ne.symm hout.2.2.2,hl⟩) ij jk kl

private lemma five_clean {e : ℤ} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (h₁ : b ≠ |c+d-e|) (h₂ : a ≠ |c+d-e|) (h₃ : a ≠ |b+d-e|)
    (h₄ : a ≠ |b+c-e|) (h₅ : a ≠ |b+c-d|) : NoSignedFour {a,b,c,d,e} := by
  apply clean_of_erasures
  · rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
      four_card bc cd de]
  intro m hm
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · rw [erase_insert (by simp only [mem_insert, mem_singleton]; omega)]
    exact noSignedFour_quad bc cd de h₁
  · rw [erase_insert_of_ne ab.ne, erase_insert (by simp only [mem_insert, mem_singleton]; omega)]
    exact noSignedFour_quad (ab.trans bc) cd de h₂
  · rw [erase_insert_of_ne (ab.trans bc).ne, erase_insert_of_ne bc.ne,
      erase_insert (by simp only [mem_insert, mem_singleton]; omega)]
    exact noSignedFour_quad ab (bc.trans cd) de h₃
  · rw [erase_insert_of_ne ((ab.trans bc).trans cd).ne, erase_insert_of_ne (bc.trans cd).ne,
      erase_insert_of_ne cd.ne, erase_insert (by simp [de.ne])]
    exact noSignedFour_quad ab bc (cd.trans de) h₄
  · rw [erase_insert_of_ne (((ab.trans bc).trans cd).trans de).ne,
      erase_insert_of_ne ((bc.trans cd).trans de).ne, erase_insert_of_ne (cd.trans de).ne,
      erase_insert_of_ne de.ne, erase_singleton]
    exact noSignedFour_quad ab bc cd h₅

/-- Take three largest elements and remove their single possible
obstruction. The next choice creates just three new obstructions. -/
lemma greedy_magnitudes (h : 9 ≤ M.card) :
    ∃ N ⊆ M, N.card = 5 ∧ NoSignedFour N := by
  obtain ⟨e,he,M₈,s₈,n₈,l₈⟩ := top (n := 8) h
  obtain ⟨d,hd,M₇,s₇,n₇,l₇⟩ := top (n := 7) n₈
  obtain ⟨c,hc,M₆,s₆,n₆,l₆⟩ := top (n := 6) n₇
  have n₅ : 5 ≤ (M₆.erase |c+d-e|).card :=
    le_trans (show 5 ≤ M₆.card - 1 by omega) pred_card_le_card_erase
  obtain ⟨b,hb,M₄,s₄,n₄,l₄⟩ := top (n := 4) n₅
  have hsmall : ({|b+d-e|,|b+c-e|,|b+c-d|} : ZS).card < M₄.card :=
    lt_of_le_of_lt card_le_three n₄
  obtain ⟨a,ha,havoid⟩ := exists_mem_notMem_of_card_lt_card hsmall
  simp only [mem_insert, mem_singleton, not_or] at havoid
  obtain ⟨ha',ha₆⟩ := mem_erase.mp (s₄ ha)
  obtain ⟨hb',hb₆⟩ := mem_erase.mp hb
  have ab := l₄ _ ha
  have bc := l₆ _ hb₆
  have cd := l₇ _ hc
  have de := l₈ _ hd
  have sm : M₆ ⊆ M := s₆.trans (s₇.trans s₈)
  refine ⟨{a,b,c,d,e}, insert_subset (sm ha₆)
    (four_subset (sm hb₆) (s₈ (s₇ hc)) (s₈ hd) he), ?_,
    five_clean ab bc cd de hb' ha' havoid.1 havoid.2.1 havoid.2.2⟩
  rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
    four_card bc cd de]

end Choose

/-- Nine distinct centered magnitudes suffice for five points
with distinct pair sums avoiding w in both parts of W. -/
theorem avoidW (h : 9 ≤ (magnitudes S w).card) :
    ∃ P ⊆ S, P.card = 5 ∧ BF P ∧ w ∉ W P := by
  obtain ⟨M,hM,hn,hf⟩ := Choose.greedy_magnitudes h
  obtain ⟨P,hP,hm,hc⟩ := pick_magnitudes hM
  have n := hc.trans hn
  exact ⟨P,hP,n,bf_avoidW_of_magnitudes n.le (by rw [hm,hc]) (hm.symm ▸ hf)⟩

end SevenOdd
