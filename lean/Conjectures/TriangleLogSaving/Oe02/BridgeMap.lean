import Conjectures.TriangleLogSaving.Oe02.Space

/-!
Relabel a bit vector on the ordered JG13 endpoints by any given
bijection. The endpoint order and list-mask identities are from the
verified JG13 prime bridge by minervaowl7.
-/
namespace OE
open Finset JG13KPrime
open scoped Classical

lemma endpoint_mem {x : ℕ} (hx : x ∈ D) : qAt x ∈ Q0 :=
  qAt_mem_Q0 x (mem_range.mp hx)

lemma endpoint_idx {x : ℕ} (hx : x ∈ D) : idx0 (qAt x) = x :=
  idx0_qAt x (mem_range.mp hx)

lemma endpoint_onto {q : ℕ} (hq : q ∈ Q0) : ∃ x ∈ D, qAt x = q := by
  rw [←qList_toFinset_eq_Q0, List.mem_toFinset] at hq
  obtain ⟨x,hx,he⟩ := List.mem_iff_getElem.mp hq
  have hh : x < nPts := hx.trans_eq (eq_of_beq h_qLen)
  exact ⟨x,mem_range.mpr hh,by rw [qAt_eq_getElem x hh]; exact he⟩

lemma idx_endpoint {q : ℕ} (hq : q ∈ Q0) : idx0 q ∈ D ∧ qAt (idx0 q) = q := by
  obtain ⟨x,hx,rfl⟩ := endpoint_onto hq
  rw [endpoint_idx hx]
  exact ⟨hx,rfl⟩

lemma bij_endpoints : bij qAt := by
  refine ⟨fun _ hx => endpoint_mem hx,?_,fun _ h => endpoint_onto h⟩
  intro x hx y hy he
  exact (endpoint_idx hx).symm.trans ((congrArg idx0 he).trans (endpoint_idx hy))

lemma bij_indices : Set.BijOn idx0 (↑Q0 : Set ℕ) (↑D : Set ℕ) := by
  refine ⟨fun _ h => (idx_endpoint h).1,?_,fun x hx => ⟨_,endpoint_mem hx,endpoint_idx hx⟩⟩
  intro x hx y hy he
  exact (idx_endpoint hx).2.symm.trans ((congrArg qAt he).trans (idx_endpoint hy).2)

noncomputable def relabel (f : ℕ → ℕ) (z : ℕ) :=
  listMask (D.filter (fun x => z.testBit (idx0 (f x)))).toList 0

lemma relabel_bit (f : ℕ → ℕ) (z x : ℕ) :
    (relabel f z).testBit x = true ↔ x ∈ D ∧ z.testBit (idx0 (f x)) = true := by
  rw [relabel,listMask_zero_testBit,List.contains_iff_mem,mem_toList,mem_filter]

lemma relabel_inside (f : ℕ → ℕ) (z : ℕ) {x : ℕ} (hx : x ∈ D) :
    (relabel f z).testBit x = z.testBit (idx0 (f x)) := by
  apply Bool.eq_iff_iff.mpr
  rw [relabel_bit,and_iff_right hx]

lemma relabel_outside (f : ℕ → ℕ) (z : ℕ) {x : ℕ} (hx : x ∉ D) :
    (relabel f z).testBit x = false := by
  simpa [hx] using (relabel_bit f z x)

lemma relabel_bound (f : ℕ → ℕ) (z : ℕ) : relabel f z < 2^171 := by
  apply Nat.lt_pow_two_of_testBit
  intro x hx
  exact relabel_outside f z (fun h => (mem_range.mp h).not_ge hx)

lemma relabel_zero (f : ℕ → ℕ) : relabel f 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [relabel_bit]

lemma relabel_xor (f : ℕ → ℕ) (a b : ℕ) :
    relabel f (a ^^^ b) = relabel f a ^^^ relabel f b := by
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Nat.testBit_xor]
  by_cases h : x ∈ D
  · rw [relabel_inside _ _ h,relabel_inside _ _ h,relabel_inside _ _ h,Nat.testBit_xor]
  · rw [relabel_outside _ _ h,relabel_outside _ _ h,relabel_outside _ _ h]
    rfl

lemma indexed {f : ℕ → ℕ} (hf : bij f) :
    Set.BijOn (fun x => idx0 (f x)) (↑D : Set ℕ) (↑D : Set ℕ) := by
  simpa only [Function.comp_def] using bij_indices.comp hf

lemma relabel_weight {f : ℕ → ℕ} (hf : bij f) (z : ℕ) : wt (relabel f z) = wt z := by
  have hi := indexed hf
  apply card_bij (fun x _ => idx0 (f x))
  · intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hi.mapsTo hx, ((relabel_bit f z x).mp h).2⟩
  · intro x hx y hy h
    exact hi.injOn (mem_filter.mp hx).1 (mem_filter.mp hy).1 h
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨x,hx,h⟩ := hi.surjOn hy
    dsimp only at h
    exact ⟨x,mem_filter.mpr ⟨hx,(relabel_bit _ _ _).mpr ⟨hx,by rw [h]; exact he⟩⟩,h⟩

lemma relabel_injective {f : ℕ → ℕ} (hf : bij f) {a b : ℕ} (ha : a < 2^171)
    (hb : b < 2^171) (h : relabel f a = relabel f b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x ∈ D
  · obtain ⟨y,hy,he⟩ := (indexed hf).surjOn hx
    rw [←he,←relabel_inside f a hy,←relabel_inside f b hy,h]
  · have hl : 171 ≤ x := le_of_not_gt fun h => hx (mem_range.mpr h)
    have hpow : 2^171 ≤ (2 : ℕ)^x := pow_le_pow_right₀ (by decide) hl
    rw [Nat.testBit_lt_two_pow (ha.trans_le hpow),Nat.testBit_lt_two_pow (hb.trans_le hpow)]

lemma T_small (i : ℕ) (hi : i < 16) : T i < 2^171 := by
  have h : rangeAll 16 (fun a => decide (T a < 2^171)) = true := by decide +kernel
  exact of_decide_eq_true ((rangeAll_eq_true_iff _ _).mp h i hi)

lemma T_bits (i : ℕ) (hi : i < 16) (j : ℕ) (hj : j < 16) :
    T (i ^^^ j) = T i ^^^ T j ∧ (T i = T j → i = j) := by
  have h : rangeAll 16 (fun a => rangeAll 16 (fun b =>
      decide (T (a ^^^ b) = T a ^^^ T b ∧ (T a = T b → a = b)))) = true := by decide +kernel
  exact of_decide_eq_true ((rangeAll_eq_true_iff _ _).mp
    ((rangeAll_eq_true_iff _ _).mp h i hi) j hj)

lemma relabel_profile {f : ℕ → ℕ} (hf : bij f) : Profile (fun i => relabel f (T i)) := by
  refine ⟨fun _ _ => relabel_bound _ _,fun _ _ => relabel_weight hf _,?_,?_,?_⟩
  · intro i hi j hj
    rw [(T_bits i hi j hj).1,relabel_xor]
  · intro i hi j hj he
    exact (T_bits i hi j hj).2 (relabel_injective hf (T_small i hi) (T_small j hj) he)
  · exact relabel_zero f
end OE
