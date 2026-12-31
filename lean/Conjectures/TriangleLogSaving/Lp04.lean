import Mathlib

namespace LP

theorem count (n r : ℕ) (w : Fin n → Fin r → ZMod 2)
    (hw : Submodule.span (ZMod 2) (Set.range w) = ⊤) :
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun u => ∑ j ∈ u, w j = 0)).card =
      2^(n-r) := by
  classical
  let L := Fintype.linearCombination (ZMod 2) w
  have hs : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    exact (Fintype.range_linearCombination (ZMod 2) w).trans hw
  have hr : r ≤ n := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_surjective hs
  let K := (Finset.univ : Finset (Fin n → ZMod 2)).filter
    (fun x => x ∈ L.toAddMonoidHom.ker)
  have hk : Nat.card L.toAddMonoidHom.ker = K.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype (fun x => x ∈ L.toAddMonoidHom.ker)
  have hc := AddSubgroup.card_ker_mul_card_of_surjective (f := L.toAddMonoidHom) hs
  rw [hk] at hc
  have cv (k : ℕ) : Nat.card (Fin k → ZMod 2) = 2^k := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
  rw [cv, cv] at hc
  have hcard : K.card = 2^(n-r) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (2:ℕ)^r by positivity)
    rw [hc, ← pow_add, Nat.sub_add_cancel hr]
  rw [← hcard]
  let enc : Finset (Fin n) → Fin n → ZMod 2 := fun u j => if j ∈ u then 1 else 0
  let dec : (Fin n → ZMod 2) → Finset (Fin n) :=
    fun x => Finset.univ.filter (fun j => x j = 1)
  have hdec (u : Finset (Fin n)) : dec (enc u) = u := by
    ext j
    simp [enc, dec]
  have henc (x : Fin n → ZMod 2) : enc (dec x) = x := by
    have hbit : ∀ z : ZMod 2, (if z = 1 then (1 : ZMod 2) else 0) = z := by decide
    funext j
    simpa only [enc, dec, Finset.mem_filter, Finset.mem_univ, true_and] using hbit (x j)
  have hsum (u : Finset (Fin n)) : L (enc u) = ∑ j ∈ u, w j := by
    simp [L, Fintype.linearCombination_apply, enc, ite_smul]
  refine Finset.card_nbij' enc dec ?_ ?_ (fun u _ => hdec u) (fun x _ => henc x)
  · intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change L (enc u) = 0
    exact (hsum u).trans (Finset.mem_filter.mp hu).2
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hsum, henc]
    exact (Finset.mem_filter.mp hx).2

end LP

namespace LP

theorem addClosed {n r : ℕ} (w : Fin n → Fin r → ZMod 2) (u v : Finset (Fin n))
    (hu : ∑ i ∈ u, w i = 0) (hv : ∑ i ∈ v, w i = 0) :
    ∑ i ∈ ((u \ v) ∪ (v \ u)), w i = 0 := by
  have h := Finset.sum_sdiff_eq_sum_sdiff_iff.mpr (hu.trans hv.symm)
  rw [Finset.sum_union disjoint_sdiff_sdiff, h, ← two_smul (ZMod 2),
    show (2 : ZMod 2) = 0 by decide, zero_smul]

end LP

namespace LP

open scoped symmDiff

private theorem cardParity {n : ℕ} (s t : Finset (Fin n)) :
    Even (s ∆ t).card ↔ (Even s.card ↔ Even t.card) := by
  have h : (s ∆ t).card + (s ∩ t).card = (s ∪ t).card := by
    rw [symmDiff_eq_sup_sdiff_inf]
    exact Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left.trans Finset.subset_union_left)
  have h' := Finset.card_union_add_card_inter s t
  simp only [Nat.even_iff]
  omega

theorem upper (n t d : ℕ) (L : Finset (Finset (Fin n))) (Z P : Finset (Fin n))
    (ht : 0 < t) (hz : Z.card = t) (h0 : ∅ ∈ L) (hc : L.card = 2^d)
    (hcl : ∀ u ∈ L, ∀ v ∈ L, (u \ v) ∪ (v \ u) ∈ L)
    (hw : ∀ u ∈ L, u ≠ ∅ → 0 < (u ∩ Z).card ∧ Even (u ∩ Z).card ∧
      (Even (u ∩ P).card → 4 ≤ (u ∩ Z).card)) :
    2^d*t ≤ 2^t := by
  classical
  obtain ⟨z, hz'⟩ := Finset.card_pos.mp (hz.symm ▸ ht : 0 < Z.card)
  let tag (u : Finset (Fin n)) := if Even (u ∩ P).card then ({z} : Finset (Fin n)) else ∅
  let enc (a : Finset (Fin n) × Fin n) := ((a.1 ∩ Z) ∆ {a.2}) ∆ tag a.1
  have parity (u : Finset (Fin n)) (hu : u ∈ L) (i : Fin n) :
      Even (enc (u,i)).card ↔ Even (u ∩ P).card := by
    have hev : Even (u ∩ Z).card := by
      by_cases h : u = ∅
      · simp [h]
      exact (hw u hu h).2.1
    change Even (((u ∩ Z) ∆ {i}) ∆ tag u).card ↔ _
    rw [cardParity, cardParity]
    by_cases h : Even (u ∩ P).card <;> simp [tag, h, hev]
  suffices (L ×ˢ Z).card ≤ Z.powerset.card by
    simpa only [Finset.card_product, Finset.card_powerset, hc, hz] using this
  refine Finset.card_le_card_of_injOn enc ?_ ?_
  · rintro ⟨u, i⟩ hu
    have hi := (Finset.mem_product.mp hu).2
    change ((u ∩ Z) ∆ {i}) ∆ tag u ∈ Z.powerset
    apply Finset.mem_powerset.mpr
    refine Finset.symmDiff_subset_union.trans (Finset.union_subset ?_ ?_)
    · exact Finset.symmDiff_subset_union.trans (Finset.union_subset Finset.inter_subset_right
        (Finset.singleton_subset_iff.mpr hi))
    unfold tag
    split
    · exact Finset.singleton_subset_iff.mpr hz'
    exact Finset.empty_subset _
  · rintro ⟨u, i⟩ hui ⟨v, j⟩ hvj he
    have hu := (Finset.mem_product.mp hui).1
    have hv := (Finset.mem_product.mp hvj).1
    have hpar : Even (u ∩ P).card ↔ Even (v ∩ P).card := by
      rw [← parity u hu i, ← parity v hv j, he]
    have htag : tag u = tag v := by simp only [tag, hpar]
    change ((u ∩ Z) ∆ {i}) ∆ tag u = ((v ∩ Z) ∆ {j}) ∆ tag v at he
    rw [htag, symmDiff_left_inj] at he
    have hd : (u ∆ v) ∩ Z = ({i} : Finset (Fin n)) ∆ {j} := by
      rw [inf_symmDiff_distrib_right]
      change (u ∩ Z) ∆ (v ∩ Z) = _
      rw [← symmDiff_left_inj (b := ({j} : Finset (Fin n))), symmDiff_assoc,
        ← he, symmDiff_symmDiff_cancel_left, symmDiff_symmDiff_cancel_right]
    have hp : Even ((u ∆ v) ∩ P).card := by
      rw [inf_symmDiff_distrib_right, cardParity]
      exact hpar
    have huv : u ∆ v ∈ L := by
      by_cases h : u ∆ v = ∅
      · rwa [h]
      exact hcl u hu v hv
    have eq : u = v := by
      by_contra hn
      have lo := (hw _ huv (mt Finset.symmDiff_eq_empty.mp hn)).2.2 hp
      have hi : ((u ∆ v) ∩ Z).card ≤ 2 := by
        rw [hd]
        exact (Finset.card_le_card Finset.symmDiff_subset_union).trans
          ((Finset.card_union_le _ _).trans (by simp))
      omega
    subst v
    rw [symmDiff_right_inj, Finset.singleton_inj] at he
    exact Prod.ext rfl he

end LP

namespace LP

theorem weight (n r : ℕ) (w : Fin n → Fin r → ZMod 2) (P : Finset (Fin n)) (i : Fin r)
    (h1 : ∀ j, w j i = 1) (hinj : Function.Injective (fun j => (w j, decide (j ∈ P))))
    (u : Finset (Fin n)) (hu : u ≠ ∅) (hz : ∑ j ∈ u, w j = 0) :
    0 < u.card ∧ Even u.card ∧ (Even (u ∩ P).card → 4 ≤ u.card) := by
  have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hu)
  have he : Even u.card := by
    apply ZMod.natCast_eq_zero_iff_even.mp
    simpa [Finset.sum_apply, h1] using congrFun hz i
  refine ⟨hp, he, ?_⟩
  intro hmark
  by_contra hsmall
  have htwo : u.card = 2 := by
    have := Nat.even_iff.mp he
    omega
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp htwo
  rw [Finset.sum_pair hab] at hz
  have hbb : w b + w b = 0 := by
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  apply hab
  apply hinj
  refine Prod.ext (add_right_cancel (hz.trans hbb.symm)) ?_
  change decide (a ∈ P) = decide (b ∈ P)
  by_cases ha : a ∈ P
  · by_cases hb : b ∈ P
    · simp [ha, hb]
    · rw [Finset.insert_inter_of_mem ha, Finset.singleton_inter_of_notMem hb] at hmark
      simp at hmark
  · by_cases hb : b ∈ P
    · rw [Finset.insert_inter_of_notMem ha, Finset.singleton_inter_of_mem hb] at hmark
      simp at hmark
    · simp [ha, hb]

end LP

namespace LP

def col (n r : ℕ) (j : Fin n) (i : Fin r) : ZMod 2 :=
  if i.val = 0 then 1 else if j.val.testBit (i.val-1) then 1 else 0

private theorem spanCols (n r : ℕ) [NeZero n]
    (h : ∀ i j : Fin r,
      (if i.val = 0 then col n r 0 j
       else col n r (Fin.ofNat n (2^(i.val-1))) j - col n r 0 j) =
        (if i = j then 1 else 0)) :
    Submodule.span (ZMod 2) (Set.range (col n r)) = ⊤ := by
  let S := Submodule.span (ZMod 2) (Set.range (col n r))
  let e : Fin r → Fin r → ZMod 2 := fun i j => if i = j then 1 else 0
  have hc (j : Fin n) : col n r j ∈ S := Submodule.subset_span ⟨j, rfl⟩
  have he (i : Fin r) : e i ∈ S := by
    by_cases hi : i.val = 0
    · have hi0 : col n r 0 = e i := by
        funext j
        simpa only [ite_eq_left hi] using h i j
      exact hi0 ▸ hc 0
    · have hi1 : col n r (Fin.ofNat n (2^(i.val-1))) - col n r 0 = e i := by
        funext j
        simpa only [ite_eq_right hi, Pi.sub_apply] using h i j
      rw [← hi1]
      exact S.sub_mem (hc _) (hc 0)
  apply top_unique
  intro x _
  have hs : (∑ i, x i • e i) = x := by
    funext j
    simp [Finset.sum_apply, e]
  rw [← hs]
  exact S.sum_mem (fun i _ => S.smul_mem (x i) (he i))

theorem span12 : Submodule.span (ZMod 2) (Set.range (col 12 4)) = ⊤ :=
  spanCols 12 4 (by decide)

theorem span25 : Submodule.span (ZMod 2) (Set.range (col 25 5)) = ⊤ :=
  spanCols 25 5 (by decide)

end LP

namespace LP

private def tag {n : ℕ} (r : ℕ) (j : Fin n) := j.val.testBit (r-1)

set_option maxHeartbeats 1200000 in
private theorem inj25 : ∀ a b : Fin 25, tag 5 a = tag 5 b →
    (∀ i, col 25 5 a i = col 25 5 b i) → a = b := by decide +kernel

private theorem inj12 : ∀ a b : Fin 12, tag 4 a = tag 4 b →
    (∀ i, col 12 4 a i = col 12 4 b i) → a = b := by decide +kernel

end LP

theorem Conjectures.TriangleLogSaving.Lp04 : (open scoped Classical in
let possible := fun t d : ℕ =>
  ∃ (n : ℕ) (L : Finset (Finset (Fin n))) (Z P : Finset (Fin n)),
    Z.card = t ∧ ∅ ∈ L ∧ L.card = 2^d ∧
    (∀ u ∈ L, ∀ v ∈ L, (u \ v) ∪ (v \ u) ∈ L) ∧
    ∀ u ∈ L, u ≠ ∅ → 0 < (u ∩ Z).card ∧ Even (u ∩ Z).card ∧
      (Even (u ∩ P).card → 4 ≤ (u ∩ Z).card)
(∀ t d : ℕ, 0 < t → possible t d → 2^d*t ≤ 2^t) ∧
  (∀ d, possible 12 d → d ≤ 8) ∧ (∀ d, possible 25 d → d ≤ 20) ∧
  possible 12 8 ∧ possible 25 20) := by
  classical
  intro possible
  have high (t d : ℕ) (ht : 0 < t) (h : possible t d) : 2^d*t ≤ 2^t := by
    obtain ⟨n,L,Z,P,hz,h0,hc,hcl,hw⟩ := h
    exact LP.upper n t d L Z P ht hz h0 hc hcl hw
  have low (n r : ℕ) [NeZero r]
      (hs : Submodule.span (ZMod 2) (Set.range (LP.col n r)) = ⊤)
      (hi : ∀ a b : Fin n, LP.tag r a = LP.tag r b →
        (∀ i, LP.col n r a i = LP.col n r b i) → a = b) : possible n (n-r) := by
    let w := LP.col n r
    let P := Finset.univ.filter (fun a : Fin n => LP.tag r a = true)
    let L := (Finset.univ : Finset (Finset (Fin n))).filter fun u => ∑ i ∈ u, w i = 0
    refine ⟨n,L,Finset.univ,P,by simp,by simp [L],LP.count n r w hs,?_,?_⟩
    · intro u hu v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, LP.addClosed w u v
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2⟩
    · intro u hu hne
      rw [Finset.inter_univ]
      apply LP.weight n r w P 0 (fun j => by simp [w,LP.col]) _ u hne (Finset.mem_filter.mp hu).2
      intro a b he
      apply hi a b
      · simpa [P] using congrArg Prod.snd he
      · exact congrFun (congrArg Prod.fst he)
  refine ⟨high,?_,?_,low 12 4 LP.span12 LP.inj12,low 25 5 LP.span25 LP.inj25⟩
  · intro d h
    have s := high 12 d (by decide) h
    by_contra! h'
    have : 2^9 ≤ 2^d := Nat.pow_le_pow_right (by decide) h'
    omega
  · intro d h
    have s := high 25 d (by decide) h
    by_contra! h'
    have : 2^21 ≤ 2^d := Nat.pow_le_pow_right (by decide) h'
    omega
