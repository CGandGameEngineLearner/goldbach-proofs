import Mathlib
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Space
namespace Twig
noncomputable section

open SIO
abbrev Tuple := ℕ × ℕ × (Fin 4 → ℂ)
abbrev Key := ℕ × ℕ × ℕ × ℤ × Bool
def height (t : ℂ) := ⌊‖t‖^2⌋₊
def tr (t : ℂ) := ⌊2*t.re⌋
def size (p : Tuple) := p.1+p.2.1+height (p.2.2 0)+1
def key (p : Tuple) : Key := (p.1,p.2.1,height (p.2.2 0),tr (p.2.2 0),decide ((p.2.2 0).im < 0))

def Valid (p : Tuple) := (height (p.2.2 0) : ℝ) = ‖p.2.2 0‖^2 ∧
    (tr (p.2.2 0) : ℝ) = 2*(p.2.2 0).re

lemma valid {q : Qd} {p : Tuple} (ht : ∃ x y : ℤ, p.2.2 0 = x+y*q.ω) : Valid p := by
  obtain ⟨x,y,he⟩ := ht
  have hO : IsO q (p.2.2 0) := by
    rw [he]
    exact (IsO.intCast x).add ((IsO.intCast y).mul IsO.ω)
  obtain ⟨n,hn⟩ := hO.normSq_nat
  rw [Complex.normSq_eq_norm_sq] at hn
  have hh : 2*(p.2.2 0).re = ((2*x-y*q.a:ℤ):ℝ) := by
    rw [he]
    simp
    linear_combination (y:ℝ)*q.re_eq
  simp only [Valid,height,tr,hn,hh,Nat.floor_natCast,Int.floor_intCast,true_and]

lemma same {p q : Tuple} (hp : Valid p) (hq : Valid q) (he : key p = key q) :
    p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 0 = q.2.2 0 := by
  simp only [key, Prod.mk.injEq, decide_eq_decide] at he
  obtain ⟨h1,h2,h3,h4,h5⟩ := he
  refine ⟨h1,h2,?_⟩
  have ht := hp.2.symm.trans ((congrArg (fun z : ℤ => (z:ℝ)) h4).trans hq.2)
  have hh := hp.1.symm.trans ((congrArg (fun z : ℕ => (z:ℝ)) h3).trans hq.1)
  have hr : (p.2.2 0).re = (q.2.2 0).re := by linarith
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hr] at hh
  apply Complex.ext hr
  have hc : (p.2.2 0).im = (q.2.2 0).im ∨ (p.2.2 0).im = -(q.2.2 0).im :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
  rcases hc with h|h
  · exact h
  by_cases hn : (p.2.2 0).im < 0
  · linarith [h5.mp hn]
  · linarith [not_lt.mp hn,not_lt.mp (mt h5.mpr hn)]

def keys (n : ℕ) : Finset Key :=
  Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n ×ˢ
    Finset.Icc (-(2*(n:ℤ))) (2*n) ×ˢ Finset.univ

lemma key_mem {p : Tuple} (h : Valid p) : key p ∈ keys (size p) := by
  have ha : |2*(p.2.2 0).re| ≤ 2*size p := by
    have h1 := Complex.abs_re_le_norm (p.2.2 0)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    unfold size
    push_cast
    nlinarith [h.1,sq_nonneg (‖p.2.2 0‖-1),Nat.cast_nonneg (α := ℝ) p.1,
      Nat.cast_nonneg (α := ℝ) p.2.1]
  rw [← h.2] at ha
  have hb : |tr (p.2.2 0)| ≤ 2*(size p:ℤ) := by exact_mod_cast ha
  simp only [keys,key,Finset.mem_product,Finset.mem_range,Finset.mem_Icc,Finset.mem_univ,and_true]
  have hs := abs_le.mp hb
  exact ⟨by unfold size;omega,by unfold size;omega,by unfold size;omega,hs⟩

lemma keys_bound {n : ℕ} (hn : 1 ≤ n) : ((keys n).card : ℝ) ≤ 10*(n:ℝ)^4 := by
  simp only [keys,Finset.card_product,Finset.card_range,Int.card_Icc,Finset.card_univ,Fintype.card_bool]
  have hh : ((2*(n:ℤ)+1 - -(2*(n:ℤ))).toNat) ≤ 5*n := by omega
  exact_mod_cast (show n*(n*(n*((2*(n:ℤ)+1 - -(2*(n:ℤ))).toNat * 2))) ≤ 10*n^4 from
    calc
      _ ≤ n*(n*(n*(5*n*2))) := by gcongr
      _ = _ := by ring)

def total : ℝ := 1 + ∑' n : ℕ, (1:ℝ)/(n:ℝ)^2
lemma total_pos : 0 < total := add_pos_of_pos_of_nonneg one_pos (tsum_nonneg (by intro i; positivity))

def LocalCount (S : Set Tuple) (L : ℝ) := ∀ (s : Finset Tuple), (↑s : Set Tuple) ⊆ S →
    ∀ n : ℕ, 1 ≤ n → (∀ p ∈ s, size p = n) → (∀ p ∈ s, ∀ q ∈ s, key p = key q) →
      (s.card : ℝ) ≤ 60/((n:ℝ)^6) * L^2

lemma sum_card {α β : Type} [DecidableEq β] (s : Finset α) (u : Finset β)
    (f : α → β) (hf : ∀ x ∈ s, f x ∈ u) (g : β → ℝ)
    (h : ∀ i ∈ u, ((s.filter (fun x => f x = i)).card:ℝ) ≤ g i) :
    (s.card:ℝ) ≤ ∑ i ∈ u, g i := by
  have he := Finset.sum_fiberwise_of_maps_to (g := f) hf (fun _ => (1:ℝ))
  simp at he
  rw [← he]
  exact Finset.sum_le_sum h

lemma sum_all {S : Set Tuple} {L : ℝ} (hv : ∀ p ∈ S, Valid p) (H : LocalCount S L) :
    S.Finite ∧ (S.ncard:ℝ) ≤ 600*total*L^2 := by
  classical
  have aux (s : Finset Tuple) (hs : (↑s:Set Tuple) ⊆ S) : (s.card:ℝ) ≤ 600*total*L^2 := by
    let u := s.image size
    have hn (n) (h : n ∈ u) : 1 ≤ n := by
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      unfold size
      omega
    have hb (n) (h : n ∈ u) : ((s.filter (fun p => size p=n)).card:ℝ) ≤
        1/(n:ℝ)^2 * (600*L^2) := by
      have hn' := hn n h
      apply le_trans (sum_card _ (keys n) key (by
        intro p hp
        obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
        rw [← he]
        exact key_mem (hv p (hs hp))) (fun _ => 60/(n:ℝ)^6 * L^2) ?_)
      · rw [Finset.sum_const,nsmul_eq_mul]
        apply (mul_le_mul_of_nonneg_right (keys_bound hn') (by positivity : 0 ≤ 60/(n:ℝ)^6 * L^2)).trans
        have : 0 < (n:ℝ) := by positivity
        apply le_of_eq
        field_simp
        <;> ring
      intro i _
      apply H _ _ _ hn'
      · intro p hp
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      · intro p hp q hq
        exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
      · intro p hp
        exact hs (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    apply (sum_card s u size (fun _ hp => Finset.mem_image_of_mem _ hp)
      (fun n => 1/(n:ℝ)^2 * (600*L^2)) hb).trans
    rw [← Finset.sum_mul]
    have hh := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum u
      (by intros; positivity)
    have ht : ∑ n ∈ u, (1:ℝ)/(n:ℝ)^2 ≤ total := hh.trans (le_add_of_nonneg_left zero_le_one)
    exact (mul_le_mul_of_nonneg_right ht (show 0 ≤ 600*L^2 by positivity)).trans (le_of_eq (by ring))
  have ht : S.Finite := by
    by_contra hh
    obtain ⟨n,hn⟩ := exists_nat_gt (600*total*L^2)
    obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hh n
    have := aux s hs
    rw [he] at this
    exact hn.not_ge this
  exact ⟨ht,by rw [Set.ncard_eq_toFinset_card _ ht]; exact aux _ (by simp)⟩

end
end Twig
