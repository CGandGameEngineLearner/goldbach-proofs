import Conjectures.TriangleLogSaving.Hj06.Arithmetic

namespace H6
open Finset

private theorem exactly_one {n x0 : ℕ} {f g : ℕ → ℕ} {S U : Finset ℕ}
    (hu : U ∈ (range 127).powerset) (hne : U.Nonempty)
    (hf : ∀ x ∈ S, test n (f x) U) (hg : full n S g)
    (he : ∀ x, x ≠ x0 → f x = g x) :
    (S.filter fun x => f x ≠ g x).card = 1 := by
  obtain ⟨x,hx,hbad⟩ := hg U hu hne
  have hn : f x ≠ g x := fun h => hbad (h ▸ hf x hx)
  have hx0 : x = x0 := by by_contra h; exact hn (he _ h)
  subst x
  refine card_eq_one.mpr ⟨x0,?_⟩
  ext y
  rw [mem_filter, mem_singleton]
  constructor
  · intro h
    by_contra hy
    exact h.2 (he _ hy)
  · rintro rfl
    exact ⟨hx,hn⟩

set_option maxRecDepth 8192 in
private theorem make_answer (facts : Facts) {f : ℕ → ℕ} (hc : covers 0 192 f)
    {n : ℕ} (hn : 1048576 ≤ n) (hn' : n < 2097152) (he : Even n)
    (m s u x0 t J : ℕ) (U : Finset ℕ) (hm : m < 4096) (hx0 : x0 < 4096) (ht : t < 64)
    (hu : U ∈ (range 127).powerset) (hne : U.Nonempty) (hw : U.card ≤ 3) (hs : short J U)
    (hm' : H5.bits 12 m = 6) (ha : H5.run 12 m s = true)
    (hb : H5.run 12 (4095-m) s = true)
    (hp : H5.dataP.testBit (x0+4096*t) = true)
    (hq : H5.dataQ.testBit (index n (x0+4096*t)) = true)
    (hslots : testSlots (H5.parityMask H5.dataP H5.dataQ J n) u 127 s = true)
    (hr : rank 127 (matrix f (1048576-n/2) u x0 (x0+4096*t) 127 s) = true) :
    answer n := by
  obtain ⟨A,B,htile,hset⟩ := facts.tiling s m hm hm' ha hb
  obtain ⟨hsub,hval⟩ := trace_valid (H5.parityMask H5.dataP H5.dataQ J n) u 127 s hslots
  have hs' : A ∪ B ⊆ trace 127 s := by
    intro x hx
    exact hsub x (hset x hx).2
  have htrace : A ∪ B = trace 127 s := eq_of_subset_of_card_le hs'
    ((trace_card 127 s).trans (union_large htile))
  let j0 := x0+4096*t
  have he0 : eligible n x0 j0 :=
    ⟨by unfold j0; omega, by unfold j0; omega,hp,hq⟩
  have hf (x : ℕ) (hx : x ∈ A ∪ B) :
      eligible n x (slot u x) ∧ test n (endpt (slot u x)) U :=
    masked facts hn hn' he (hset x hx).1 hs (hval x (by rw [← htrace]; exact hx))
  have hg (x : ℕ) (hx : x ∈ A ∪ B) : eligible n x (swapped u x0 j0 x) := by
    by_cases hy : x = x0
    · rw [hy, swapped_eq]
      exact he0
    · rw [swapped_ne _ _ _ _ hy]
      exact (hf x hx).1
  let left := fun x => endpt (slot u x)
  let right := fun x => endpt (swapped u x0 j0 x)
  have hall : full n (A ∪ B) right := by
    intro V hv hvne
    have hv' := mem_powerset.mp hv
    by_contra h
    have hk : ∀ x ∈ trace 127 s,
        killed V (fetch f (index n (swapped u x0 j0 x))).testBit := by
      intro x hx
      rw [← htrace] at hx
      have htest : test n (right x) V := by by_contra hbad; exact h ⟨x,hx,hbad⟩
      exact killed_of_test facts hc hn hn' he (hg _ hx) hv' htest
    have hrows := matrix_killed f (1048576-n/2) u x0 j0 127 s V hv' hk
    exact hvne.ne_empty (rank_full 127 _ (by decide) hr V hv' hrows)
  have htest : ∀ x ∈ A ∪ B, test n (left x) U := fun x hx => (hf x hx).2
  refine ⟨A,B,htile,U,hu,hne,hw,left,right,
    (fun x hx => eligible_lift facts hn hn' he (hf _ hx).1),
    (fun x hx => eligible_lift facts hn hn' he (hg _ hx)),htest,hall,?_⟩
  exact exactly_one (x0 := x0) hu hne htest hall fun x hx =>
    congrArg endpt (swapped_ne u x0 j0 x hx).symm

private theorem of_trial (facts : Facts) {f : ℕ → ℕ} (hc : covers 0 192 f)
    {n : ℕ} (hn : 1048576 ≤ n) (hn' : n < 2097152) (he : Even n)
    {m a b c seed x t : ℕ} (hm : m < 4096) (hx : x < 4096) (ht : t < 64)
    (h : trial f n m a b c seed x t = true) : answer n := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨htr,hm'⟩,ha⟩,hb⟩,hp⟩,hq⟩,hslots⟩,hr⟩ := h
  obtain ⟨U,hu,hne,hw,hs⟩ := facts.relation a b c htr
  exact make_answer facts hc hn hn' he m _ _ x t _ U hm hx ht hu hne hw hs
    hm' ha hb hp hq hslots hr

theorem solve (facts : Facts) {f : ℕ → ℕ} (hc : covers 0 192 f)
    (hi : interval f 0 349525) (n : ℕ)
    (hn : n ∈ (Ico 1048576 2097152).filter fun n => Even n ∧ ¬3 ∣ n) : answer n := by
  obtain ⟨h,he,hd⟩ := mem_filter.mp hn
  obtain ⟨hl,hr⟩ := mem_Ico.mp h
  have hindex : ∃ i < 349525, H5.center i = n := by
    obtain ⟨k,hk⟩ := he
    have hr' : (n-1048576) % 6 ≠ 2 := by
      intro h2
      exact hd ⟨349526+2*((n-1048576)/6),by omega⟩
    by_cases h0 : (n-1048576) % 6 = 0
    · refine ⟨2*((n-1048576)/6),by omega,?_⟩
      unfold H5.center
      omega
    · have h4 : (n-1048576) % 6 = 4 := by omega
      refine ⟨2*((n-1048576)/6)+1,by omega,?_⟩
      unfold H5.center
      omega
  obtain ⟨i,hil,eq⟩ := hindex
  obtain ⟨w,hw⟩ := hi i (Nat.zero_le _) hil
  obtain ⟨m,a,b,c,seed,x,t,hm,hx,ht,htrial⟩ := decode hw
  rw [eq] at htrial
  exact of_trial facts hc hl hr he hm hx ht htrial

end H6
