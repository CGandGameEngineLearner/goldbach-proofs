import Conjectures.TriangleLogSaving.Dn04.Base

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

def clearPairList (s a : ℕ) (es : List ℕ) (wr : Bool) (x c : ℕ) : Bool :=
  if c = 0 then
    let z := if wr then x+s else x
    z == a || es.contains z
  else if c % 2 = 1 then bad x ((c-1)/2) else bad (x+s) ((c-2)/2)

def coverRowList (s a : ℕ) (es : List ℕ) (wr : Bool) (i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (x,c)::ys =>
    let r := coverRowList s a es wr i ys
    if x % 15015 == i && clearPairList s a es wr x c then (1 <<< (x/15015)) ||| r else r

lemma cover_okList {s a : ℕ} {es : List ℕ} {wr : Bool} {x : ℕ} (hx : x ∈ A) (hy : x+s ∈ A)
    (xs : List (ℕ × ℕ))
    (h : (coverRowList s a es wr (x % 15015) xs).testBit (x/15015) = true) :
    (if wr then x+s else x) = a ∨ (if wr then x+s else x) ∈ es := by
  induction xs with
  | nil => simp [coverRowList] at h
  | cons z ys ih =>
    obtain ⟨y,c⟩ := z
    simp only [coverRowList] at h
    split at h
    · rename_i hg
      rw [Bool.and_eq_true,beq_iff_eq] at hg
      rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with h|h
      · obtain ⟨hm,hc⟩ := hg
        have : y = x := by omega
        subst y
        unfold clearPairList at hc
        split at hc
        · simpa only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] using hc
        · split at hc
          · exact (genuine hx _ hc).elim
          · exact (genuine hy _ hc).elim
      · exact ih h
    · exact ih h

def screenList (R : Rows) (s a : ℕ) (es : List ℕ) (wr : Bool) (xs : List (ℕ × ℕ)) : Bool :=
  eachRow (fun i =>
    let z := possible R s i
    z == 0 || z &&& coverRowList s a es wr i xs == z)
    1500 (DN03.active false false s s)

lemma screen_okList {R : Rows} (htab : RowsOK R) {s a : ℕ} {es : List ℕ} {wr : Bool}
    {xs : List (ℕ × ℕ)} (h : screenList R s a es wr xs = true)
    {x : ℕ} (hx : x ∈ A) (hy : x+s ∈ A) :
    (if wr then x+s else x) = a ∨ (if wr then x+s else x) ∈ es := by
  obtain ⟨hm,hn⟩ := possible_ok htab hx hy
  have hv := eachRow_sound h hm
  simp only [Bool.or_eq_true,beq_iff_eq] at hv
  rcases hv with hv|hv
  · simp [hv] at hn
  · apply cover_okList hx hy xs
    have q := congrArg (fun v : ℕ => v.testBit (x/15015)) hv
    simpa only [Nat.testBit_and,hn,Bool.true_and] using q

def restrictedList (h a : ℕ) (es : List ℕ) := ∀ x y, links h x y → x = a ∨ x ∈ es

lemma certifyList {R : Rows} (htab : RowsOK R) {h a : ℕ} {es : List ℕ} (hh : h < k)
    {xs ys : List (ℕ × ℕ)} (h₀ : screenList R h a es false xs = true)
    (h₁ : screenList R (k-h) a es true ys = true) : restrictedList h a es := by
  rintro x y ⟨hx,hy,rfl⟩
  have hxk := mem_range.mp (mem_filter.mp hx).1
  by_cases ht : x+h < k
  · rw [Nat.mod_eq_of_lt ht] at hy
    exact screen_okList htab h₀ hx hy
  · have he : (x+h) % k + (k-h) = x := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (show x+h-k < k by omega)]
      omega
    have hb := screen_okList htab h₁ hy (by rwa [he])
    simpa only [↓reduceIte,he] using hb

lemma swap {S T : Finset ℕ} (H : Hyp S T) : Hyp T S :=
  ⟨H.ht,H.hs,fun d hd => (H.hd d hd).symm,fun h hh => (H.hc h hh).symm⟩

lemma bounded (S T : Finset ℕ) (x : ℕ) : sign S T x ≤ 1 ∧ -1 ≤ sign S T x := by
  unfold sign
  split_ifs <;> omega

private lemma keepForced {S T : Finset ℕ} (H : Hyp S T) {x : ℕ}
    (hf : forces x) (hx : x ∈ T) : x ∈ S := by
  by_contra h
  exact hf S T H.hs H.ht H.hd (mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩))

/-- If both endpoints occur on the first side, every possible pair on the
second side also occurs there. The autocorrelation equality then forces the
pair starting at x to occur on both sides. -/
private lemma pairUpper {S T : Finset ℕ} (H : Hyp S T) {x y h : ℕ} {es : List ℕ}
    (hh : h < k) (hxy : (x+h) % k = y)
    (hr : restrictedList h x es) (off : ∀ t ∈ es, forces t ∧ forces ((t+h) % k)) :
    sign S T x + sign S T y ≤ 1 := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · let E (W : Finset ℕ) := W.filter fun j => (j+h) % k ∈ W
      have hxs : x ∈ E S := mem_filter.mpr ⟨hx,hxy.symm ▸ hy⟩
      have sub : E T ⊆ E S := by
        intro j hj
        obtain ⟨ht,hu⟩ := mem_filter.mp hj
        rcases hr j ((j+h) % k) ⟨H.ht ht,H.ht hu,rfl⟩ with rfl|hts
        · exact hxs
        · obtain ⟨hf,hg⟩ := off j hts
          exact mem_filter.mpr ⟨keepForced H hf ht,keepForced H hg hu⟩
      have eq : E T = E S := eq_of_subset_of_card_le sub (H.hc h (mem_range.mpr hh)).le
      rw [← eq] at hxs
      obtain ⟨ht,hu⟩ := mem_filter.mp hxs
      rw [hxy] at hu
      simp [sign,hx,hy,ht,hu]
    · simp only [sign,hy,↓reduceIte]
      split_ifs <;> omega
  · simp only [sign,hx,↓reduceIte]
    split_ifs <;> omega

lemma block {S T : Finset ℕ} (H : Hyp S T) {x y h : ℕ} {es : List ℕ}
    (hh : h < k) (hxy : (x+h) % k = y)
    (hr : restrictedList h x es) (off : ∀ t ∈ es, forces t ∧ forces ((t+h) % k)) :
    sign S T x + sign S T y ≤ 1 ∧ -1 ≤ sign S T x + sign S T y := by
  refine ⟨pairUpper H hh hxy hr off,?_⟩
  have hu := pairUpper (swap H) hh hxy hr off
  unfold sign at hu ⊢
  omega

end JD4
end
