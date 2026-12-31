import Mathlib
namespace GF1351

private theorem enum (S : Finset ℤ) :
    ∃ a : ℕ → ℤ, (∀ i < S.card, a i ∈ S) ∧
      (∀ i j, i < j → j < S.card → a i < a j) ∧
      S = (Finset.range S.card).image a := by
  let a := fun i : ℕ => if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have e (i : ℕ) (h : i < S.card) : a i = S.orderEmbOfFin rfl ⟨i,h⟩ := by simp [a,h]
  have mem (i : ℕ) (h : i < S.card) : a i ∈ S := by rw [e i h]; exact S.orderEmbOfFin_mem _ _
  refine ⟨a,mem,?_,?_⟩
  · intro i j hi hj
    rw [e i (hi.trans hj),e j hj]
    exact (S.orderEmbOfFin rfl).strictMono hi
  · ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := (show z ∈ Set.range (S.orderEmbOfFin rfl) by
        rw [S.range_orderEmbOfFin]; exact hz)
      exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, (e _ _).trans hi⟩
    · intro hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      exact mem i (Finset.mem_range.mp hi)

private theorem gap (n : ℕ) (p : ℕ → ℕ) (hp : ∀ i, i+1 < n → p i < p (i+1))
    (i j : ℕ) (hi : i ≤ j) (hj : j < n) : p i + j ≤ p j + i := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := ih (by omega)
    have := hp j hj
    omega

private theorem rank (S : Finset ℤ) (p q : ℕ) (a b : ℕ → ℤ) (hp : 0 < p) (hq : 0 < q)
    (ha : ∀ i j, i < j → j < p → a i < a j)
    (hb : ∀ i j, i < j → j < q → b i < b j)
    (h : ∀ i < p, ∀ j < q, a i + b j ∈ S) :
    p + q ≤ S.card + 1 ∧
    (p + q = S.card + 1 → ∀ i < p, ∀ j < q, ∀ k < p, ∀ l < q,
      i+j=k+l → a i + b j = a k + b l) := by
  let r (x : ℤ) := (S.filter (· < x)).card
  have lt (x y : ℤ) (hx : x ∈ S) (hxy : x < y) : r x < r y := by
    apply Finset.card_lt_card
    refine ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
      lt_trans (Finset.mem_filter.mp hz).2 hxy⟩, fun e => ?_⟩
    exact (lt_irrefl x) (Finset.mem_filter.mp (e (Finset.mem_filter.mpr ⟨hx,hxy⟩))).2
  let R (i j : ℕ) := r (a i + b j)
  have hi (j : ℕ) (hj : j < q) := gap p (fun i => R i j) (fun i hi =>
    lt _ _ (h i (by omega) j hj) (by have := ha i (i+1) (by omega) hi; omega))
  have hj (i : ℕ) (hi : i < p) := gap q (fun j => R i j) (fun j hj =>
    lt _ _ (h i hi j (by omega)) (by have := hb j (j+1) (by omega) hj; omega))
  have lo (i j : ℕ) (hx : i < p) (hy : j < q) : i+j ≤ R i j := by
    have h1 := hi 0 hq 0 i (by omega) hx
    have h2 := hj i hx 0 j (by omega) hy
    omega
  have top : R (p-1) (q-1) < S.card := by
    apply Finset.card_lt_card
    exact ⟨Finset.filter_subset _ _, fun e => (lt_irrefl _)
      (Finset.mem_filter.mp (e (h _ (by omega) _ (by omega)))).2⟩
  refine ⟨by have := lo (p-1) (q-1) (by omega) (by omega); omega,?_⟩
  intro he
  have eq (i j : ℕ) (hx : i < p) (hy : j < q) : R i j = i+j := by
    have h1 := hi j hy i (p-1) (by omega) (by omega)
    have h2 := hj (p-1) (by omega) j (q-1) (by omega) (by omega)
    have := lo i j hx hy
    omega
  intro i h1 j h2 k h3 l h4 e
  have E : r (a i + b j) = r (a k + b l) :=
    (eq i j h1 h2).trans (e.trans (eq k l h3 h4).symm)
  rcases lt_trichotomy (a i + b j) (a k + b l) with he|he|he
  · exact ((lt _ _ (h _ h1 _ h2) he).ne E).elim
  · exact he
  · exact ((lt _ _ (h _ h3 _ h4) he).ne E.symm).elim
end GF1351
set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Gf01 : (open scoped Classical in
∀ D C H : Finset ℤ, D.Nonempty → (∀ d ∈ D, 0 < d) →
 H.Nonempty → Disjoint C H →
let f := fun z : ℤ => (if z ∈ C then (1:ℤ) else 0) - (if z ∈ H then 1 else 0)
(∀ d ∈ D, ∀ z : ℤ, f z + f (z-d) = 0 ∨ f z + f (z-d) = 1) →
H.card + 2*D.card ≤ C.card+1 ∧
 (H.card + 2*D.card = C.card+1 → 2 ≤ H.card →
  ∃ a h : ℤ, 0 < h ∧
    H = (Finset.range H.card).image (fun j => a+2*h*(j:ℤ)) ∧
    D = (Finset.range D.card).image (fun j => h*(2*(j:ℤ)+1)) ∧
    C = H.biUnion (fun x => (D.image (fun d => x+d)) ∪ (D.image (fun d => x-d))))) := by
  classical
  intro D C H hD pos hH hCH f hf
  have hp := Finset.card_pos.mpr hH
  have hq := Finset.card_pos.mpr hD
  have hval (x : ℤ) (hx : x ∈ H) : f x = -1 := by
    have hn : x ∉ C := Finset.disjoint_left.mp hCH.symm hx
    simp [f,hx,hn]
  have forced (x : ℤ) (hx : x ∈ H) (d : ℤ) (hd : d ∈ D) :
      x+d ∈ C ∧ x-d ∈ C := by
    have h1 := hf d hd (x+d)
    have h2 := hf d hd x
    rw [add_sub_cancel_right,hval x hx] at h1
    rw [hval x hx] at h2
    constructor
    · by_contra hn
      simp only [f,hn,ite_false] at h1
      split at h1 <;> omega
    · by_contra hn
      simp only [f,hn,ite_false] at h2
      split at h2 <;> omega
  let T := H.biUnion (fun x => (D.image (fun d => x+d)) ∪ (D.image (fun d => x-d)))
  have sub : T ⊆ C := by
    intro z hz
    obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp hz
    rcases Finset.mem_union.mp he with he|he
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
      exact (forced _ hx _ hd).1
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
      exact (forced _ hx _ hd).2
  obtain ⟨a,ha,sa,ea⟩ := GF1351.enum H
  obtain ⟨d,hd,sd,ed⟩ := GF1351.enum D
  let b (j : ℕ) := if j < D.card then -d (D.card-1-j) else d (j-D.card)
  have sb (i j : ℕ) (hi : i < j) (hj : j < 2*D.card) : b i < b j := by
    unfold b
    split_ifs with h1 h2
    · exact neg_lt_neg (sd _ _ (by omega) (by omega))
    · exact lt_trans (neg_lt_zero.mpr (pos _ (hd _ (by omega)))) (pos _ (hd _ (by omega)))
    · omega
    · exact sd _ _ (by omega) (by omega)
  have hh (i : ℕ) (hi : i < H.card) (j : ℕ) (hj : j < 2*D.card) : a i + b j ∈ T := by
    apply Finset.mem_biUnion.mpr
    refine ⟨a i,ha i hi,Finset.mem_union.mpr ?_⟩
    unfold b
    split
    · exact Or.inr (Finset.mem_image.mpr ⟨_,hd (D.card-1-j) (by omega), sub_eq_add_neg _ _⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨_,hd (j-D.card) (by omega),rfl⟩)
  obtain ⟨hb,hr⟩ := GF1351.rank T _ _ a b hp (by exact Nat.mul_pos (by decide : 0<2) hq) sa sb hh
  have ht := Finset.card_le_card sub
  refine ⟨by omega,?_⟩
  intro he h2
  have eq := hr (by omega)
  have bm : b (D.card-1) = - d 0 := by simp only [b,ite_eq_left (show D.card-1 < D.card by omega),Nat.sub_self]
  have bp (i : ℕ) : b (D.card+i) = d i := by simp [b]
  have step (i : ℕ) (hi : i+1 < H.card) : a (i+1) = a i + 2*d 0 := by
    have e := eq (i+1) hi (D.card-1) (by omega) i (by omega) (D.card+0) (by omega) (by omega)
    rw [bm,bp] at e
    omega
  have eH (i : ℕ) (hi : i < H.card) : a i = a 0 + 2*d 0*(i:ℤ) := by
    induction i with
    | zero => simp
    | succ i ih => rw [step i hi,ih (by omega), Nat.cast_succ]; ring
  have eD (i : ℕ) (hi : i < D.card) : d i = d 0 * (2*(i:ℤ)+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := eq 1 (by omega) (D.card+i) (by omega) 0 hp (D.card+(i+1)) (by omega) (by omega)
      rw [bp,bp,eH 1 (by omega), ih (by omega)] at e
      rw [Nat.cast_succ]
      push_cast at e
      linarith
  refine ⟨a 0,d 0,pos _ (hd _ hq),ea.trans ?_,ed.trans ?_,
    (Finset.eq_of_subset_of_card_le sub (by omega)).symm⟩
  · have e := Finset.image_congr (s := Finset.range H.card) (f := a)
      (g := fun i : ℕ => a 0 + 2*d 0*(i:ℤ)) (fun i hi => eH i (Finset.mem_range.mp hi))
    rw [e]
    ext z
    simp
  · have e := Finset.image_congr (s := Finset.range D.card) (f := d)
      (g := fun i : ℕ => d 0 * (2*(i:ℤ)+1)) (fun i hi => eD i (Finset.mem_range.mp hi))
    rw [e]
    ext z
    simp
