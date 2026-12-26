import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Signs

noncomputable section
namespace Quarter
open Finset BH04
open scoped Classical

lemma half_split {α : Type} (S : Finset α) (f : α → ℕ) :
    ∃ m : ℕ, 2 * (S.filter (fun i => f i < m)).card ≤ S.card ∧
      2 * (S.filter (fun i => m < f i)).card ≤ S.card := by
  have hex : ∃ m : ℕ, 2 * (S.filter (fun i => m < f i)).card ≤ S.card := by
    refine ⟨S.sup f,?_⟩
    have he : S.filter (fun i => S.sup f < f i) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i hi =>
        (mem_filter.mp hi).2.not_ge (le_sup (mem_filter.mp hi).1)
    rw [he,card_empty,mul_zero]; omega
  let m := Nat.find hex
  refine ⟨m,?_,Nat.find_spec hex⟩
  by_cases hz : m = 0
  · simp [hz]
  have hlt : m-1 < Nat.find hex := by change m-1 < m; omega
  have hh := Nat.find_min hex hlt
  have he : S.filter (fun i => f i < m) = S.filter (fun i => ¬ m-1 < f i) := by
    ext i; simp only [mem_filter]; apply and_congr_right; intro; omega
  rw [he]
  have ht := card_filter_add_card_filter_not (s := S) (fun i => m-1 < f i)
  omega

lemma four_triangle (a b : ℝ) : (a+b)^4 ≤ 256 * a^4 + (7/4:ℝ) * b^4 := by
  have h : (a+b)^2 ≤ 6*a^2 + (6/5:ℝ)*b^2 := by nlinarith [sq_nonneg (5*a-b)]
  have h1 := pow_le_pow_left₀ (sq_nonneg _) h 2
  nlinarith only [h1,sq_nonneg (24*a^2-b^2),sq_nonneg (b^2),sq_nonneg (a^2),
    sq_nonneg (15*a^2-b^2)]

variable {E : Type} [Fintype E]

def initial (S : Finset (Finset E)) (f : Finset E → ℕ) (n : ℕ) :=
  S.filter (fun J => f J ≤ n)

lemma syn_initial {l : ℕ} (S : Finset (Finset E)) (c : Finset E → ℝ)
    (hS : ∀ J ∈ S, J.card = l) (hc : ∀ J ∈ S, |c J| ≤ 1)
    (f : Finset E → ℕ) (n : (E → Bool) → ℕ) :
    probE coin (fun w => syn (initial S f (n w)) c w ^ 4) ≤
      1024*((3:ℝ)^l * S.card)^2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hS'
    · simp [initial,syn,average_const]
    obtain ⟨m,hl,hr⟩ := half_split S f
    let U := S.filter (fun i => f i < m)
    let V := S.filter (fun i => m < f i)
    let W := S.filter (fun i => f i ≤ m)
    have hs : 0 < S.card := card_pos.mpr hS'
    have hu : U ⊂ S := ⟨filter_subset _ _,fun h => by have hh := card_le_card h; unfold U at hh; omega⟩
    have hv : V ⊂ S := ⟨filter_subset _ _,fun h => by have hh := card_le_card h; unfold V at hh; omega⟩
    have hw : W ⊆ S := filter_subset _ _
    have hU := ih U hu (fun J h => hS J (hu.1 h)) (fun J h => hc J (hu.1 h))
    have hV := ih V hv (fun J h => hS J (hv.1 h)) (fun J h => hc J (hv.1 h))
    have hW := syn_moment W c (l:=l) (fun J h => hS J (hw h)) (fun J h => hc J (hw h)) ∅
      (fun _ _ => empty_subset _)
    simp only [card_empty, Nat.sub_zero] at hW
    have hstep (w : E → Bool) :
        syn (initial S f (n w)) c w ^ 4 ≤
        syn (initial U f (n w)) c w ^ 4 +
        (256*syn W c w ^ 4 + (7/4:ℝ)*syn (initial V f (n w)) c w ^ 4) := by
      rcases lt_or_ge (n w) m with hh|hh
      · have he : initial S f (n w) = initial U f (n w) := by
          ext J; simp only [initial,U,mem_filter]; exact ⟨fun h => ⟨⟨h.1,lt_of_le_of_lt h.2 hh⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
        rw [he]; exact le_add_of_nonneg_right (by positivity)
      · have hdis : Disjoint W (initial V f (n w)) := disjoint_left.mpr fun J h h' =>
          (mem_filter.mp (mem_filter.mp h').1).2.not_ge (mem_filter.mp h).2
        have he : initial S f (n w) = W ∪ initial V f (n w) := by
          ext J; simp only [initial,W,V,mem_union,mem_filter]
          constructor
          · intro h; rcases le_or_gt (f J) m with a|a
            · exact .inl ⟨h.1,a⟩
            · exact .inr ⟨⟨h.1,a⟩,h.2⟩
          · rintro (h|h)
            · exact ⟨h.1,h.2.trans hh⟩
            · exact ⟨h.1.1,h.2⟩
        have ha : syn (initial S f (n w)) c w = syn W c w + syn (initial V f (n w)) c w := by
          rw [he,syn,sum_union hdis]; rfl
        rw [ha]
        exact (four_triangle _ _).trans (le_add_of_nonneg_left (by positivity))
    refine (probE_mono coin_ok hstep).trans ?_
    rw [probE_add,probE_add,probE_const_mul,probE_const_mul]
    refine (add_le_add hU (add_le_add (mul_le_mul_of_nonneg_left hW (by norm_num))
      (mul_le_mul_of_nonneg_left hV (by norm_num)))).trans ?_
    have hup : (U.card:ℝ) ≤ (S.card:ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num),mul_comm]; exact_mod_cast hl
    have hvp : (V.card:ℝ) ≤ (S.card:ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num),mul_comm]; exact_mod_cast hr
    have hwp : (W.card:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast card_le_card hw
    calc _ ≤ 1024*((3:ℝ)^l*(S.card/2:ℝ))^2 +
          (256*((3:ℝ)^l*S.card)^2 + 7/4*(1024*((3:ℝ)^l*(S.card/2:ℝ))^2)) := by gcongr
      _ ≤ _ := by nlinarith only [sq_nonneg ((3:ℝ)^l*S.card)]

lemma second_of_fourth {q : E → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (f : (E → Bool) → ℝ) {a : ℝ} (ha : 0 ≤ a) (h : probE q (fun w => f w ^ 4) ≤ a^2) :
    probE q (fun w => f w ^ 2) ≤ a := by
  have hc := average_cs hq (fun w => f w ^ 2) (fun _ => 1)
  simp only [mul_one,one_pow,probE_one,←pow_mul,show 2*2=4 by decide] at hc
  exact le_of_sq_le_sq (hc.trans h) ha

lemma signed_prefix {l : ℕ} (S : Finset (Finset E)) (c : Finset E → ℝ)
    (hS : ∀ J ∈ S, J.card = l) (hc : ∀ J ∈ S, |c J| ≤ 1)
    (f : Finset E → ℕ) (n : (E → Bool) → ℕ) :
    probE coin (fun w => syn (initial S f (n w)) c w ^ 2) ≤ 32 * 3^l * S.card := by
  apply second_of_fourth coin_ok _ (by positivity)
  exact (syn_initial S c hS hc f n).trans_eq (by ring)
end Quarter
