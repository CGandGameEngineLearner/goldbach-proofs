import Mathlib
import Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance
import Conjectures.EdgePublic.TothPrescribedReturnGraph.LayeredNetwork

/-!
# Flip-Invariant Switch-Path Entropy and Multi-Path Factorization

Generalizes the switch-path relative-entropy subadditivity of
`Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance` to arbitrary
logbook-determined, two-reader-toggle-invariant events `H`, and derives:
- `cfgProb_all_hit_le_prod`: exact factorization for simultaneous pin-hitting `(D5)`.
- `cfgProb_total_hit_gt_le`: Gibbs variational bound for multi-path total return-step tails `(D4)`.
-/

namespace TothPRG

open Finset BigOperators
open scoped Classical

noncomputable section

section FlipEntropyAbstract

variable {n m : ℕ} {base : Equiv.Perm (Fin n)} {a b : Fin m → Fin n}
variable {P T : Finset (Fin n)} {p : Fin m → ℝ}

/-- Agreement of logbook at `i ∈ P` implies agreement of both `hit` and `nxt`. -/
lemma hit_eq_of_logbook (ab : TothNet.sep a b) {i : Fin n} (hi : i ∈ P)
    {ω' ω : TothNet.Bits m}
    (he : TothNet.logbook base a b P i ω' = TothNet.logbook base a b P i ω) :
    TothNet.hit (TothNet.net base a b ω') P i = TothNet.hit (TothNet.net base a b ω) P i ∧
    TothNet.nxt (TothNet.net base a b ω') P i = TothNet.nxt (TothNet.net base a b ω) P i := by
  have hag := TothNet.agree he
  have htr := TothNet.traceEq ab hi hag
  refine ⟨?_, htr.2⟩
  have ht : ∀ k : ℕ, k ≤ TothNet.hit (TothNet.net base a b ω) P i →
      ((TothNet.net base a b ω' : Fin n → Fin n)^[k]) i =
      ((TothNet.net base a b ω : Fin n → Fin n)^[k]) i := fun k hk =>
    TothNet.walkEq ab fun t hu j hj =>
      hag j ((TothNet.asked ab).mpr ⟨_, ⟨t, lt_of_lt_of_le hu hk, rfl⟩, hj⟩)
  have ha := TothNet.hs (TothNet.net base a b ω) hi
  have hb := TothNet.hs (TothNet.net base a b ω') hi
  have hl := hb.2.2.2 _ ha.1 (by rw [ht _ le_rfl]; exact ha.2.2.1)
  exact le_antisymm hl (ha.2.2.2 _ hb.1 (by rw [← ht _ hl]; exact hb.2.2.1))

/-- If every step of `g` on `cover f P T` matches some step of `f` on `cover f P T`,
then `cover g P T ⊆ cover f P T`. -/
private lemma cover_subset_of_step {f g : Equiv.Perm (Fin n)} (h : T ⊆ P)
    (hf : ∀ z, TothNet.cover f P T z → ∃ y, TothNet.cover f P T y ∧ g z = f y)
    {z : Fin n} (hz : TothNet.cover g P T z) : TothNet.cover f P T z := by
  obtain ⟨x, hx, k, hk, rfl⟩ := hz
  have hp := TothNet.hs g (h hx)
  induction k with
  | zero => exact TothNet.start f h hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨u, hu, he⟩ := hf _ (ih (by omega))
    rw [he]
    rcases TothNet.advance h hu with hm | hm
    · obtain ⟨i, hi, hi'⟩ := Finset.mem_image.mp hm
      have hl := hp.2.2.2 (k + 1) (by omega)
        (by rw [Function.iterate_succ_apply', he, ← hi']; exact (TothNet.hs f (h hi)).2.2.1)
      omega
    · exact hm.2

/-- Two-reader switch toggle preserves the entire `cover` set of visited vertices. -/
lemma cover_double_eq (ab : TothNet.sep a b) (h : T ⊆ P) {j : Fin m} {ω' ω : TothNet.Bits m}
    (hd : ∀ l, l ≠ j → ω' l = ω l)
    (hdbl : 1 < (TothNet.readers base a b P T j ω).card) (z : Fin n) :
    TothNet.cover (TothNet.net base a b ω') P T z ↔
    TothNet.cover (TothNet.net base a b ω) P T z := by
  have aux : ∀ (u v : TothNet.Bits m), (∀ l, l ≠ j → u l = v l) →
      1 < (TothNet.readers base a b P T j v).card →
      ∀ w, TothNet.cover (TothNet.net base a b u) P T w →
        TothNet.cover (TothNet.net base a b v) P T w := by
    intro u v huv hv w hw
    have both : TothNet.cover (TothNet.net base a b v) P T (a j) ∧
        TothNet.cover (TothNet.net base a b v) P T (b j) := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hv
      obtain ⟨hx, hx'⟩ := (TothNet.readAt ab).mp hx
      obtain ⟨hy, hy'⟩ := (TothNet.readAt ab).mp hy
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
      · exact False.elim (hxy (TothNet.partUniq (h hx) (h hy) hx' hy'))
      · exact ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩
      · exact ⟨⟨y, hy, hy'⟩, x, hx, hx'⟩
      · exact False.elim (hxy (TothNet.partUniq (h hx) (h hy) hx' hy'))
    apply cover_subset_of_step h _ hw
    intro q hq
    by_cases he : TothNet.edge a b j q
    · let y := TothNet.flipAt a b v j (TothNet.flipAt a b u j q)
      have hy : TothNet.edge a b j y := TothNet.preserves a b v (TothNet.preserves a b u he)
      refine ⟨y, ?_, ?_⟩
      · rcases hy with hy | hy
        · rw [hy]; exact both.1
        · rw [hy]; exact both.2
      · rw [TothNet.acts ab u he, TothNet.acts ab v hy]
        by_cases hvb : v j = true <;> simp [y, TothNet.flipAt, hvb]
    · exact ⟨q, hq, TothNet.localNet ab base (fun l hl => huv l (fun he' => he (he' ▸ hl)))⟩
  have hdbl' : 1 < (TothNet.readers base a b P T j ω').card := by
    rw [TothNet.readEq ab h hd]; exact hdbl
  exact ⟨aux ω' ω hd hdbl z, aux ω ω' (fun l hl => (hd l hl).symm) hdbl' z⟩

/-- The sum of hitting times over `i ∈ T` equals the cardinality of `cover f P T`. -/
lemma sum_hit_eq_card_cover (f : Equiv.Perm (Fin n)) (h : T ⊆ P) :
    ∑ i ∈ T, TothNet.hit f P i = (Finset.univ.filter (TothNet.cover f P T)).card := by
  let seg : Fin n → Finset (Fin n) := fun i =>
    (Finset.range (TothNet.hit f P i)).image (fun k => ((f : Fin n → Fin n)^[k]) i)
  have hcard : ∀ i ∈ T, (seg i).card = TothNet.hit f P i := by
    intro i hi
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := Finset.mem_range.mp (Finset.mem_coe.mp hk₁)
    have h2 := Finset.mem_range.mp (Finset.mem_coe.mp hk₂)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hback : ((f : Fin n → Fin n)^[k₂ - k₁]) i = i := by
        have hiter : ((f : Fin n → Fin n)^[k₁]) (((f : Fin n → Fin n)^[k₂ - k₁]) i) =
            ((f : Fin n → Fin n)^[k₁]) i := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact heq.symm
        exact (f.injective.iterate k₁) hiter
      have hmin := (TothNet.hs f (h hi)).2.2.2 (k₂ - k₁) (by omega) (by rw [hback]; exact h hi)
      omega
    · have hback : ((f : Fin n → Fin n)^[k₁ - k₂]) i = i := by
        have hiter : ((f : Fin n → Fin n)^[k₂]) (((f : Fin n → Fin n)^[k₁ - k₂]) i) =
            ((f : Fin n → Fin n)^[k₂]) i := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact heq
        exact (f.injective.iterate k₂) hiter
      have hmin := (TothNet.hs f (h hi)).2.2.2 (k₁ - k₂) (by omega) (by rw [hback]; exact h hi)
      omega
  have hdisj : Set.PairwiseDisjoint (T : Set (Fin n)) seg := by
    intro i hi i' hi' hne
    change Disjoint (seg i) (seg i')
    rw [Finset.disjoint_left]
    intro z hz hz'
    rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
    rcases Finset.mem_image.mp hz' with ⟨l, hl, heq⟩
    have h1 : TothNet.part f P i (((f : Fin n → Fin n)^[k]) i) :=
      ⟨k, Finset.mem_range.mp hk, rfl⟩
    have h2 : TothNet.part f P i' (((f : Fin n → Fin n)^[k]) i) :=
      ⟨l, Finset.mem_range.mp hl, heq⟩
    exact hne (TothNet.partUniq (h hi) (h hi') h1 h2)
  have hbiUnion : T.biUnion seg = Finset.univ.filter (TothNet.cover f P T) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
      Finset.mem_univ, true_and, seg, TothNet.cover, TothNet.part]
  rw [← hbiUnion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl (fun i hi => (hcard i hi).symm)

/-- Two-reader switch toggle preserves the total hitting time `∑ i ∈ T, hit f P i`. -/
lemma sum_hit_double_eq (ab : TothNet.sep a b) (h : T ⊆ P) {j : Fin m} {ω' ω : TothNet.Bits m}
    (hd : ∀ l, l ≠ j → ω' l = ω l)
    (hdbl : 1 < (TothNet.readers base a b P T j ω).card) :
    ∑ i ∈ T, TothNet.hit (TothNet.net base a b ω') P i =
    ∑ i ∈ T, TothNet.hit (TothNet.net base a b ω) P i := by
  rw [sum_hit_eq_card_cover _ h, sum_hit_eq_card_cover _ h]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact cover_double_eq ab h hd hdbl z

private lemma flip_invariant (ab : TothNet.sep a b) (h : T ⊆ P) {j : Fin m} {ω : TothNet.Bits m}
    {H : TothNet.Bits m → ℝ} {F : TothNet.Bits m → Fin n → ℝ}
    (h1 : (TothNet.readers base a b P T j ω).Nonempty)
    (hflip : 1 < (TothNet.readers base a b P T j ω).card → H (TothNet.toggle j ω) = H ω)
    (hf : ∀ i ∈ T, TothNet.logbook base a b P i (TothNet.toggle j ω) =
      TothNet.logbook base a b P i ω → F (TothNet.toggle j ω) i = F ω i) :
    TothNet.err T (TothNet.readers base a b P T j (TothNet.toggle j ω))
      (H (TothNet.toggle j ω)) (F (TothNet.toggle j ω)) =
    TothNet.err T (TothNet.readers base a b P T j ω) (H ω) (F ω) := by
  have hd : ∀ l, l ≠ j → TothNet.toggle j ω l = ω l := fun _ hl => TothNet.other hl
  unfold TothNet.err
  rw [TothNet.readEq ab h hd]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    by_cases hr : i ∈ TothNet.readers base a b P T j ω
    · simp [hr]
    · have he := (TothNet.traceEq ab (base := base) (ω' := TothNet.toggle j ω) (ω := ω) (h hi)
        (fun l hl => hd l (fun he => hr (Finset.mem_filter.mpr ⟨hi, he ▸ hl⟩)))).1
      rw [hf i hi he]
  · rcases (show 1 ≤ (TothNet.readers base a b P T j ω).card from Finset.card_pos.mpr h1).eq_or_lt with e | e
    · simp [← e]
    · rw [hflip e]

private lemma flip_leaf (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    {C : Finset (TothNet.Bits m)} {H : TothNet.Bits m → ℝ} {F : TothNet.Bits m → Fin n → ℝ}
    (hc : 0 < ∑ ω ∈ C, TothNet.mass p ω)
    (ht : (∑ ω ∈ C, TothNet.mass p ω * H ω) = ∑ ω ∈ C, TothNet.mass p ω)
    (hlog : ∀ ω ∈ C, ∀ v ∈ C,
      (∀ i ∈ T, TothNet.logbook base a b P i v = TothNet.logbook base a b P i ω) → H v = H ω)
    (hf : ∀ ω ∈ C, ∀ i ∈ T, 0 ≤ F ω i ∧ (0 < TothNet.mass p ω → 0 < H ω → 0 < F ω i))
    (he : ∀ ω ∈ C, ∀ v ∈ C, ∀ i ∈ T,
      TothNet.logbook base a b P i v = TothNet.logbook base a b P i ω) :
    ∑ ω ∈ C, TothNet.mass p ω * TothNet.gain T (H ω) (F ω) ≤ 0 := by
  apply Finset.sum_nonpos
  intro ω hω
  rcases (TothNet.mass0 hp ω).eq_or_lt with hm | hm
  · rw [← hm, zero_mul]
  have hH : H ω = 1 := by
    apply mul_left_cancel₀ hc.ne'
    rw [mul_one, Finset.sum_mul]
    refine Eq.trans ?_ ht
    apply Finset.sum_congr rfl
    intro v hv
    rw [hlog ω hω v hv (he ω hω v hv)]
  rw [hH]
  exact mul_nonpos_of_nonneg_of_nonpos hm.le
    (TothNet.unitBound fun i hi => (hf ω hω i hi).2 hm (by rw [hH]; exact zero_lt_one))

private lemma flip_merge (ab : TothNet.sep a b) (h : T ⊆ P) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    {C : Finset (TothNet.Bits m)} {j : Fin m} {H : TothNet.Bits m → ℝ} {F : TothNet.Bits m → Fin n → ℝ}
    (hc : 0 < ∑ ω ∈ C, TothNet.mass p ω)
    (hH : ∀ ω ∈ C, 0 ≤ H ω)
    (ht : (∑ ω ∈ C, TothNet.mass p ω * H ω) = ∑ ω ∈ C, TothNet.mass p ω)
    (hflip : ∀ ω ∈ C, 1 < (TothNet.readers base a b P T j ω).card → H (TothNet.toggle j ω) = H ω)
    (hf : ∀ ω ∈ C, ∀ i ∈ T, 0 ≤ F ω i ∧ (0 < TothNet.mass p ω → 0 < H ω → 0 < F ω i))
    (he : ∀ ω ∈ C, ∀ v ∈ C, ∀ i ∈ T,
      TothNet.logbook base a b P i v = TothNet.logbook base a b P i ω → F v i = F ω i)
    (hC : ∀ ω ∈ C, TothNet.toggle j ω ∈ C)
    (hr : ∀ ω ∈ C, (TothNet.readers base a b P T j ω).Nonempty)
    (ih : ∀ u, 0 < TothNet.rate p C j H u →
      ∑ ω ∈ TothNet.cell C j u, TothNet.mass p ω *
        TothNet.gain T (H ω / TothNet.rate p C j H u)
          (TothNet.adj (TothNet.readers base a b P T j ω) (TothNet.rate p C j H u) (F ω)) ≤ 0) :
    ∑ ω ∈ C, TothNet.mass p ω * TothNet.gain T (H ω) (F ω) ≤ 0 := by
  let r := TothNet.rate p C j H
  let R := TothNet.readers base a b P T j
  let K := fun ω => TothNet.err T (R ω) (H ω) (F ω)
  let G := fun u ω => TothNet.gain T (H ω / r u) (TothNet.adj (R ω) (r u) (F ω))
  have hc' := TothNet.orth p hC (TothNet.rate p C j H) K (fun ω hw =>
    flip_invariant ab h (hr ω hw) (hflip ω hw) (he ω hw _ (hC ω hw)))
  rw [TothNet.average hp ht hc hC] at hc'
  have hm : (∑ ω ∈ C, TothNet.mass p ω * (r (ω j) * G (ω j) ω)) ≤ 0 := by
    rw [← TothNet.rows C j]
    apply Finset.sum_nonpos
    intro u _
    calc
      _ = r u * (∑ ω ∈ TothNet.cell C j u, TothNet.mass p ω * G u ω) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω hw
        rw [(Finset.mem_filter.mp hw).2]
        ring
      _ ≤ 0 := by
        rcases (show 0 ≤ r u from TothNet.rate0 hp hH _).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos h0.le (ih u h0)
  calc
    _ ≤ ∑ ω ∈ C, (TothNet.mass p ω * (r (ω j) * G (ω j) ω) +
        TothNet.mass p ω * ((r (ω j) - 1) * K ω)) := by
      apply Finset.sum_le_sum
      intro ω hw
      rw [← mul_add]
      rcases (TothNet.mass0 hp ω).eq_or_lt with h0 | h0
      · simp [← h0]
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      exact TothNet.charge (hH ω hw) (TothNet.rate0 hp hH _) (TothNet.ratio hp hH hw h0)
        (fun i hi => ⟨(hf ω hw i hi).1, (hf ω hw i hi).2 h0⟩)
        (Finset.filter_subset _ _) (hr ω hw)
    _ ≤ 0 := by
      rw [Finset.sum_add_distrib]
      exact add_nonpos hm hc'.le

private lemma flip_dual (ab : TothNet.sep a b) (h : T ⊆ P) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    {C : Finset (TothNet.Bits m)} {H : TothNet.Bits m → ℝ} {F : TothNet.Bits m → Fin n → ℝ}
    (hH : ∀ ω ∈ C, 0 ≤ H ω)
    (ht : (∑ ω ∈ C, TothNet.mass p ω * H ω) = ∑ ω ∈ C, TothNet.mass p ω)
    (hlog : ∀ ω ∈ C, ∀ v ∈ C,
      (∀ i ∈ T, TothNet.logbook base a b P i v = TothNet.logbook base a b P i ω) → H v = H ω)
    (hflip : ∀ j, ∀ ω ∈ C, 1 < (TothNet.readers base a b P T j ω).card → H (TothNet.toggle j ω) = H ω)
    (hf : ∀ ω ∈ C, ∀ i ∈ T, 0 ≤ F ω i ∧ (0 < TothNet.mass p ω → 0 < H ω → 0 < F ω i))
    (he : ∀ ω ∈ C, ∀ v ∈ C, ∀ i ∈ T,
      TothNet.logbook base a b P i v = TothNet.logbook base a b P i ω → F v i = F ω i)
    (U : Finset (Fin m))
    (hs : ∀ ω ∈ C, ∀ v ∈ C, ∀ j ∉ U, v j = ω j)
    (hu : ∀ j ∈ U, ∀ ω ∈ C, TothNet.toggle j ω ∈ C) :
    ∑ ω ∈ C, TothNet.mass p ω * TothNet.gain T (H ω) (F ω) ≤ 0 := by
  induction U using Finset.strongInductionOn generalizing H F C with
  | _ U ih =>
    rcases (show 0 ≤ ∑ ω ∈ C, TothNet.mass p ω from
      Finset.sum_nonneg fun ω _ => TothNet.mass0 hp ω).eq_or_lt with hc | hc
    · exact le_of_eq (Finset.sum_eq_zero fun ω hw => by
        rw [(Finset.sum_eq_zero_iff_of_nonneg (fun v _ => TothNet.mass0 hp v)).mp hc.symm ω hw,
          zero_mul])
    by_cases ha : ∃ ω ∈ C, ∃ i ∈ T, ∃ j ∈ U, j ∈ TothNet.ask a b (TothNet.net base a b ω) P i
    · obtain ⟨j, hj, hr⟩ := TothNet.chooseBit ab h hs ha
      apply flip_merge ab h hp hc hH ht (hflip j) hf he (hu j hj) hr
      intro u hy
      let y := TothNet.rate p C j H u
      let R := TothNet.readers base a b P T j
      have sub : TothNet.cell C j u ⊆ C := Finset.filter_subset _ _
      refine ih (U.erase j) (Finset.erase_ssubset hj) (H := fun ω => H ω / y)
        (F := fun ω => TothNet.adj (R ω) y (F ω)) (C := TothNet.cell C j u)
        (fun ω hw => div_nonneg (hH ω (sub hw)) hy.le)
        (TothNet.childNorm hp hH hy) ?_ ?_ ?_ ?_ ?_ ?_
      · intro ω hw v hv heq
        rw [hlog ω (sub hw) v (sub hv) heq]
      · intro k ω hw hcard
        rw [hflip k ω (sub hw) hcard]
      · intro ω hw i hi
        obtain ⟨hn, hp'⟩ := hf ω (sub hw) i hi
        have ha' (h' : 0 < H ω / y) : 0 < H ω := by simpa using (lt_div_iff₀ hy).mp h'
        unfold TothNet.adj
        split
        · exact ⟨div_nonneg hn hy.le, fun h1 h2 => div_pos (hp' h1 (ha' h2)) hy⟩
        · exact ⟨hn, fun h1 h2 => hp' h1 (ha' h2)⟩
      · intro ω hw v hv i hi heq
        have hm : i ∈ R v ↔ i ∈ R ω := by
          simp only [R, TothNet.readers, Finset.mem_filter, TothNet.askEq heq]
        unfold TothNet.adj
        simp only [hm, he ω (sub hw) v (sub hv) i hi heq]
      · intro ω hw v hv k hk
        by_cases hjk : k = j
        · subst k
          exact (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm
        · exact hs ω (sub hw) v (sub hv) k (fun h' => hk (Finset.mem_erase.mpr ⟨hjk, h'⟩))
      · intro k hk ω hw
        obtain ⟨hne, hk⟩ := Finset.mem_erase.mp hk
        exact Finset.mem_filter.mpr ⟨hu k hk ω (sub hw),
          (TothNet.other hne.symm).trans (Finset.mem_filter.mp hw).2⟩
    · apply flip_leaf hp hc ht hlog hf
      intro ω hw v hv i hi
      exact (TothNet.traceEq ab (h hi) (fun j hj => hs ω hw v hv j
        (fun hj' => ha ⟨ω, hw, i, hi, j, hj', hj⟩))).1

/-- Generalized switch-path relative-entropy subadditivity for any logbook-determined,
two-reader-toggle-invariant density `H`. -/
theorem entropy_of_flip_invariant (ab : TothNet.sep a b) (h : T ⊆ P)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) {H : TothNet.Bits m → ℝ}
    (hH : ∀ ω, 0 ≤ H ω)
    (ht : (∑ ω, TothNet.mass p ω * H ω) = 1)
    (hlog : ∀ ω v, (∀ i ∈ T, TothNet.logbook base a b P i v = TothNet.logbook base a b P i ω) →
      H v = H ω)
    (hflip : ∀ j ω, 1 < (TothNet.readers base a b P T j ω).card → H (TothNet.toggle j ω) = H ω) :
    let v := fun ω => TothNet.mass p ω * H ω
    let L := TothNet.logbook base a b P
    (∑ i ∈ T, ∑ l ∈ Finset.univ.image (L i), TothNet.wt v (L i) l *
      Real.log (TothNet.wt v (L i) l / TothNet.wt (TothNet.mass p) (L i) l)) ≤
      ∑ ω, v ω * Real.log (v ω / TothNet.mass p ω) := by
  intro v L
  let G := fun i l => TothNet.wt v (L i) l / TothNet.wt (TothNet.mass p) (L i) l
  let F := fun ω i => G i (L i ω)
  have hv (ω) : 0 ≤ v ω := mul_nonneg (TothNet.mass0 hp ω) (hH ω)
  have hf (ω) (i) (_ : i ∈ T) : 0 ≤ F ω i ∧ (0 < TothNet.mass p ω → 0 < H ω → 0 < F ω i) :=
    ⟨div_nonneg (TothNet.wt0 hv _ _) (TothNet.wt0 (TothNet.mass0 hp) _ _),
      fun h1 h2 => div_pos (TothNet.wtp hv _ (mul_pos h1 h2)) (TothNet.wtp (TothNet.mass0 hp) _ h1)⟩
  have he (ω u) (i) (_ : i ∈ T) (heq : L i u = L i ω) : F u i = F ω i := by
    rw [show F u i = G i (L i u) from rfl, heq]
  have hlogs : (∑ i ∈ T, ∑ ω, TothNet.mass p ω * H ω * Real.log (F ω i)) ≤
      ∑ ω, TothNet.mass p ω * H ω * Real.log (H ω) := by
    have hg := flip_dual ab h hp (C := Finset.univ) (H := H) (F := F) (fun ω _ => hH ω)
      (ht.trans (TothNet.mass1 p).symm) (fun ω _ v _ => hlog ω v) (fun j ω _ => hflip j ω)
      (fun ω _ => hf ω) (fun ω _ v _ => he ω v) Finset.univ (by simp) (by simp)
    unfold TothNet.gain at hg
    simp only [mul_sub, Finset.mul_sum, mul_add, mul_one, ← mul_assoc] at hg
    rw [Finset.sum_sub_distrib] at hg
    apply sub_nonpos.mp
    refine le_trans (le_of_eq ?_) hg
    congr 1
    rw [Finset.sum_comm (s := Finset.univ) (t := T)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, TothNet.mass1,
      TothNet.normF hp ht (L i), add_sub_cancel_right]
  refine le_trans (le_of_eq ?_) (hlogs.trans (le_of_eq ?_))
  · apply Finset.sum_congr rfl
    intro i _
    exact TothNet.collect v (L i) (fun l => Real.log (G i l))
  · apply Finset.sum_congr rfl
    intro ω _
    dsimp only [v]
    by_cases hm : TothNet.mass p ω = 0
    · simp [hm]
    rw [mul_div_cancel_left₀ _ hm]

/-- Gibbs variational bound on any logbook-determined, two-reader-toggle-invariant event `E`
equipped with single-path logbook-determined weights `W i ω`. -/
theorem tothNet_flip_invariant_prob_le (ab : TothNet.sep a b) (h : T ⊆ P)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (E : TothNet.Bits m → Prop)
    (hE_log : ∀ ω v, (∀ i ∈ T, TothNet.logbook base a b P i v = TothNet.logbook base a b P i ω) →
      (E v ↔ E ω))
    (hE_flip : ∀ j ω, 1 < (TothNet.readers base a b P T j ω).card → (E (TothNet.toggle j ω) ↔ E ω))
    (W : Fin n → TothNet.Bits m → ℝ)
    (hW_nn : ∀ i ∈ T, ∀ ω, 0 ≤ W i ω)
    (hW_log : ∀ i ∈ T, ∀ ω v, TothNet.logbook base a b P i v = TothNet.logbook base a b P i ω →
      W i v = W i ω)
    {c : ℝ} (hc : 0 < c)
    (hW_lb : ∀ ω, E ω → (∀ i ∈ T, 0 < W i ω) ∧ c ≤ ∏ i ∈ T, W i ω) :
    (∑ ω : TothNet.Bits m, if E ω then TothNet.mass p ω else 0) ≤
      c⁻¹ * ∏ i ∈ T, ∑ ω : TothNet.Bits m, TothNet.mass p ω * W i ω := by
  let Z : ℝ := ∑ ω : TothNet.Bits m, if E ω then TothNet.mass p ω else 0
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg (fun ω _ => by split_ifs <;> [exact TothNet.mass0 hp ω; exact le_rfl])
  have hM_nn : ∀ i ∈ T, 0 ≤ ∑ ω : TothNet.Bits m, TothNet.mass p ω * W i ω := fun i hi =>
    Finset.sum_nonneg (fun ω _ => mul_nonneg (TothNet.mass0 hp ω) (hW_nn i hi ω))
  rcases hZ_nn.eq_or_lt with hZ0 | hZpos
  · change Z ≤ _
    rw [← hZ0]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (Finset.prod_nonneg hM_nn)
  let H : TothNet.Bits m → ℝ := fun ω => if E ω then Z⁻¹ else 0
  let v : TothNet.Bits m → ℝ := fun ω => TothNet.mass p ω * H ω
  let L := TothNet.logbook base a b P
  have hH_nn : ∀ ω, 0 ≤ H ω := fun ω => by dsimp only [H]; split_ifs <;> [exact inv_nonneg.mpr hZpos.le; exact le_rfl]
  have hv_nn : ∀ ω, 0 ≤ v ω := fun ω => mul_nonneg (TothNet.mass0 hp ω) (hH_nn ω)
  have ht : (∑ ω : TothNet.Bits m, TothNet.mass p ω * H ω) = 1 := by
    have h1 : (∑ ω : TothNet.Bits m, TothNet.mass p ω * H ω) = Z * Z⁻¹ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro ω _
      dsimp only [H]; split_ifs <;> ring
    rw [h1, mul_inv_cancel₀ hZpos.ne']
  have hent := entropy_of_flip_invariant ab h hp hH_nn ht
    (fun ω u hlu => by dsimp only [H]; exact ite_eq_ite_of_iff (hE_log ω u hlu) (fun _ => rfl) (fun _ => rfl))
    (fun j ω hcard => by dsimp only [H]; exact ite_eq_ite_of_iff (hE_flip j ω hcard) (fun _ => rfl) (fun _ => rfl))
  -- Witness `ω₀` with `E ω₀` and `0 < mass p ω₀`:
  have hM_pos : ∀ i ∈ T, 0 < ∑ ω : TothNet.Bits m, TothNet.mass p ω * W i ω := by
    intro i hi
    have hex : ∃ ω : TothNet.Bits m, 0 < if E ω then TothNet.mass p ω else 0 := by
      by_contra hno; push Not at hno
      have hle : Z ≤ 0 := Finset.sum_nonpos (fun ω _ => hno ω)
      linarith only [hZpos, hle]
    obtain ⟨ω₀, hω₀⟩ := hex
    have hE0 : E ω₀ := by by_contra hne; simp [hne] at hω₀
    have hm0 : 0 < TothNet.mass p ω₀ := by simpa [hE0] using hω₀
    have hterm : 0 < TothNet.mass p ω₀ * W i ω₀ := mul_pos hm0 ((hW_lb ω₀ hE0).1 i hi)
    exact Finset.sum_pos' (fun ω _ => mul_nonneg (TothNet.mass0 hp ω) (hW_nn i hi ω))
      ⟨ω₀, Finset.mem_univ ω₀, hterm⟩
  -- For each `i ∈ T`, Gibbs inequality: `∑ v ω * log (W i ω) - log M_i ≤ KL(ν_{L_i} || μ_{L_i})`:
  have hgibbs : ∀ i ∈ T,
      (∑ ω : TothNet.Bits m, v ω * Real.log (W i ω)) -
        Real.log (∑ ω : TothNet.Bits m, TothNet.mass p ω * W i ω) ≤
      ∑ l ∈ Finset.univ.image (L i), TothNet.wt v (L i) l *
        Real.log (TothNet.wt v (L i) l / TothNet.wt (TothNet.mass p) (L i) l) := by
    intro i hi
    set M_i := ∑ ω : TothNet.Bits m, TothNet.mass p ω * W i ω
    have hMi_pos : 0 < M_i := hM_pos i hi
    -- Define weight as a function of logbook `l`:
    let wOf : List (Fin m × Bool) → ℝ := fun l =>
      if h : ∃ ω : TothNet.Bits m, L i ω = l then W i (Classical.choose h) else 0
    have hwOf_eq : ∀ ω : TothNet.Bits m, wOf (L i ω) = W i ω := by
      intro ω
      have hex : ∃ u : TothNet.Bits m, L i u = L i ω := ⟨ω, rfl⟩
      simp only [wOf, hex, dite_true]
      exact hW_log i hi ω (Classical.choose hex) (Classical.choose_spec hex)
    have hwOf_nn : ∀ l, 0 ≤ wOf l := fun l => by
      dsimp only [wOf]; split_ifs with hex
      · exact hW_nn i hi _
      · exact le_rfl
    have hsum_v : ∑ l ∈ Finset.univ.image (L i), TothNet.wt v (L i) l = 1 := by
      have h1 := TothNet.collect v (L i) (fun _ => (1 : ℝ))
      simp only [mul_one] at h1
      exact h1.trans ht
    have hsum_M : ∑ l ∈ Finset.univ.image (L i), TothNet.wt (TothNet.mass p) (L i) l * wOf l = M_i := by
      rw [TothNet.collect]
      exact Finset.sum_congr rfl (fun ω _ => by rw [hwOf_eq ω])
    have hsum_log : ∑ ω : TothNet.Bits m, v ω * Real.log (W i ω) =
        ∑ l ∈ Finset.univ.image (L i), TothNet.wt v (L i) l * Real.log (wOf l) := by
      rw [TothNet.collect]
      exact Finset.sum_congr rfl (fun ω _ => by rw [hwOf_eq ω])
    rw [hsum_log, show Real.log M_i = ∑ l ∈ Finset.univ.image (L i), TothNet.wt v (L i) l * Real.log M_i by
      rw [← Finset.sum_mul, hsum_v, one_mul], ← Finset.sum_sub_distrib]
    suffices hdiff : ∑ l ∈ Finset.univ.image (L i),
        (TothNet.wt v (L i) l * Real.log (wOf l) - TothNet.wt v (L i) l * Real.log M_i -
         TothNet.wt v (L i) l * Real.log (TothNet.wt v (L i) l / TothNet.wt (TothNet.mass p) (L i) l)) ≤ 0 by
      rw [Finset.sum_sub_distrib] at hdiff; linarith only [hdiff]
    have hpt : ∀ l ∈ Finset.univ.image (L i),
        TothNet.wt v (L i) l * Real.log (wOf l) - TothNet.wt v (L i) l * Real.log M_i -
        TothNet.wt v (L i) l * Real.log (TothNet.wt v (L i) l / TothNet.wt (TothNet.mass p) (L i) l) ≤
        TothNet.wt (TothNet.mass p) (L i) l * wOf l / M_i - TothNet.wt v (L i) l := by
      intro l _
      set pl := TothNet.wt v (L i) l
      set ql := TothNet.wt (TothNet.mass p) (L i) l
      have hpl_nn : 0 ≤ pl := TothNet.wt0 hv_nn (L i) l
      have hql_nn : 0 ≤ ql := TothNet.wt0 (TothNet.mass0 hp) (L i) l
      rcases hpl_nn.eq_or_lt with hpl0 | hpl_pos
      · rw [← hpl0]
        simp only [zero_mul, sub_zero]
        exact div_nonneg (mul_nonneg hql_nn (hwOf_nn l)) hMi_pos.le
      · -- Since `0 < pl`, there is `ω` with `L i ω = l`, `E ω`, and `0 < mass p ω`, hence `0 < ql` and `0 < wOf l`!
        have hex_pos : ∃ ω : TothNet.Bits m, L i ω = l ∧ 0 < v ω := by
          by_contra hno; push Not at hno
          have hle : pl ≤ 0 := Finset.sum_nonpos (fun ω _ => by
            split_ifs with heq
            · exact hno ω heq
            · exact le_rfl)
          linarith only [hpl_pos, hle]
        obtain ⟨ω, hLω, hvω⟩ := hex_pos
        have hEω : E ω := by
          by_contra hne; simp [v, H, hne] at hvω
        have hmω : 0 < TothNet.mass p ω := by
          by_contra hle; push Not at hle
          have hm0 : TothNet.mass p ω = 0 := le_antisymm hle (TothNet.mass0 hp ω)
          simp [v, hm0] at hvω
        have hql_pos : 0 < ql := by
          dsimp only [ql]; rw [← hLω]; exact TothNet.wtp (TothNet.mass0 hp) (L i) hmω
        have hwl_pos : 0 < wOf l := by
          rw [← hLω, hwOf_eq ω]; exact (hW_lb ω hEω).1 i hi
        have hratio_pos : 0 < ql * wOf l / (M_i * pl) := by positivity
        have hlog_eq : Real.log (wOf l) - Real.log M_i - Real.log (pl / ql) =
            Real.log (ql * wOf l / (M_i * pl)) := by
          rw [Real.log_div hpl_pos.ne' hql_pos.ne',
            Real.log_div (mul_pos hql_pos hwl_pos).ne' (mul_pos hMi_pos hpl_pos).ne',
            Real.log_mul hql_pos.ne' hwl_pos.ne', Real.log_mul hMi_pos.ne' hpl_pos.ne']
          ring
        have h1 : pl * (Real.log (wOf l) - Real.log M_i - Real.log (pl / ql)) =
            pl * Real.log (ql * wOf l / (M_i * pl)) := congrArg (pl * ·) hlog_eq
        have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hratio_pos) hpl_pos.le
        have h3 : pl * (ql * wOf l / (M_i * pl) - 1) = ql * wOf l / M_i - pl := by
          have hpl_ne : pl ≠ 0 := hpl_pos.ne'
          field_simp
        linarith only [h1, h2, h3]
    calc ∑ l ∈ Finset.univ.image (L i), _
        ≤ ∑ l ∈ Finset.univ.image (L i),
            (TothNet.wt (TothNet.mass p) (L i) l * wOf l / M_i - TothNet.wt v (L i) l) :=
          Finset.sum_le_sum hpt
      _ = (∑ l ∈ Finset.univ.image (L i), TothNet.wt (TothNet.mass p) (L i) l * wOf l) / M_i -
            ∑ l ∈ Finset.univ.image (L i), TothNet.wt v (L i) l := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      _ = M_i / M_i - 1 := by rw [hsum_M, hsum_v]
      _ = 0 := by rw [div_self hMi_pos.ne', sub_self]
  -- Combine `hgibbs` over `i ∈ T` with `hent`:
  have hRHS_ent : ∑ ω : TothNet.Bits m, v ω * Real.log (v ω / TothNet.mass p ω) = Real.log Z⁻¹ := by
    have h1 : ∑ ω : TothNet.Bits m, v ω * Real.log (v ω / TothNet.mass p ω) =
        ∑ ω : TothNet.Bits m, v ω * Real.log Z⁻¹ := by
      apply Finset.sum_congr rfl; intro ω _
      by_cases hm : TothNet.mass p ω = 0
      · simp [v, hm]
      · by_cases hE : E ω
        · have hv_eq : v ω / TothNet.mass p ω = Z⁻¹ := by
            dsimp only [v, H]; simp only [hE, ite_true]; exact mul_div_cancel_left₀ _ hm
          rw [hv_eq]
        · simp [v, H, hE]
    rw [h1, ← Finset.sum_mul, ht, one_mul]
  have hLHS_lb : Real.log c ≤ ∑ i ∈ T, ∑ ω : TothNet.Bits m, v ω * Real.log (W i ω) := by
    rw [Finset.sum_comm]
    have h1 : Real.log c = ∑ ω : TothNet.Bits m, v ω * Real.log c := by
      rw [← Finset.sum_mul, ht, one_mul]
    rw [h1]
    apply Finset.sum_le_sum; intro ω _
    by_cases hE : E ω
    · rw [← Finset.mul_sum, ← Real.log_prod (fun i hi => ((hW_lb ω hE).1 i hi).ne')]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hc (hW_lb ω hE).2) (hv_nn ω)
    · simp [v, H, hE]
  have hsum_gibbs := Finset.sum_le_sum hgibbs
  rw [Finset.sum_sub_distrib] at hsum_gibbs
  have hlog_prod : ∑ i ∈ T, Real.log (∑ ω : TothNet.Bits m, TothNet.mass p ω * W i ω) =
      Real.log (∏ i ∈ T, ∑ ω : TothNet.Bits m, TothNet.mass p ω * W i ω) :=
    (Real.log_prod (fun i hi => (hM_pos i hi).ne')).symm
  have hlog_ineq : Real.log c ≤
      Real.log (∏ i ∈ T, ∑ ω : TothNet.Bits m, TothNet.mass p ω * W i ω) + Real.log Z⁻¹ := by
    linarith only [hLHS_lb, hsum_gibbs, hent, hRHS_ent, hlog_prod]
  have hprod_pos : 0 < ∏ i ∈ T, ∑ ω : TothNet.Bits m, TothNet.mass p ω * W i ω :=
    Finset.prod_pos hM_pos
  rw [← Real.log_mul hprod_pos.ne' (inv_pos.mpr hZpos).ne'] at hlog_ineq
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_log hc, Real.exp_log (mul_pos hprod_pos (inv_pos.mpr hZpos))] at hexp
  have hmul : c * Z ≤ ∏ i ∈ T, ∑ ω : TothNet.Bits m, TothNet.mass p ω * W i ω := by
    have h1 := mul_le_mul_of_nonneg_right hexp hZpos.le
    rw [mul_assoc, inv_mul_cancel₀ hZpos.ne', mul_one] at h1
    exact h1
  have h2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2

end FlipEntropyAbstract

/-! ## Bridge to `LayeredNetwork`: Factorization for `(D5)` and Gibbs Tail for `(D4)` -/

section LayeredBridge

/-- Setup bridging `LayeredNetwork` to `TothNet` for any pin set `P` and starting subset `T_start ⊆ P`. -/
private theorem cfgProb_flip_invariant_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P T_start : Finset (VNet d L N)) (hsub : T_start ⊆ P)
    (E : SwCfg d L N hd → Prop)
    (W : VNet d L N → SwCfg d L N hd → ℝ)
    (hW_nn : ∀ v ∈ T_start, ∀ ω, 0 ≤ W v ω)
    {c : ℝ} (hc : 0 < c)
    (hW_lb : ∀ ω, E ω → (∀ v ∈ T_start, 0 < W v ω) ∧ c ≤ ∏ v ∈ T_start, W v ω)
    -- `E` depends only on the tuple `(nextPinV, hitStep)` on `T_start` AND is invariant when
    -- both `T_start.image (nextPinV P ω)` and `∑ v ∈ T_start, hitStep P ω v` are unchanged:
    (hE_eq : ∀ ω₁ ω₂,
      T_start.image (nextPinV hL hd hN P ω₁) = T_start.image (nextPinV hL hd hN P ω₂) →
      ∑ v ∈ T_start, hitStep hL hd hN P ω₁ v = ∑ v ∈ T_start, hitStep hL hd hN P ω₂ v →
      (E ω₁ ↔ E ω₂))
    -- Each `W v` depends only on `(nextPinV P ω v, hitStep P ω v)`:
    (hW_eq : ∀ v ∈ T_start, ∀ ω₁ ω₂,
      nextPinV hL hd hN P ω₁ v = nextPinV hL hd hN P ω₂ v →
      hitStep hL hd hN P ω₁ v = hitStep hL hd hN P ω₂ v →
      W v ω₁ = W v ω₂) :
    cfgProb (L := L) (N := N) (hd := hd) β q E ≤
      c⁻¹ * ∏ v ∈ T_start, cfgExp (L := L) (N := N) (hd := hd) β q (W v) := by
  set nV := Fintype.card (VNet d L N)
  set nSw := Fintype.card (SwIdx d L N hd)
  set eV : VNet d L N ≃ Fin nV := Fintype.equivFin (VNet d L N)
  set eSw : SwIdx d L N hd ≃ Fin nSw := Fintype.equivFin (SwIdx d L N hd)
  set baseF : Equiv.Perm (Fin nV) := eV.permCongr (basePerm hd hN)
  set aF : Fin nSw → Fin nV := fun j => eV (portA (eSw.symm j))
  set bF : Fin nSw → Fin nV := fun j => eV (portB (eSw.symm j))
  set pF : Fin nSw → ℝ := fun j => swProb β q (eSw.symm j)
  set PF : Finset (Fin nV) := P.map eV.toEmbedding
  set TF : Finset (Fin nV) := T_start.map eV.toEmbedding
  have hinj : TothNet.sep aF bF := by
    rintro ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ h
    have h' : (fun z : SwIdx d L N hd × Bool => if z.2 then portB z.1 else portA z.1)
        (eSw.symm j₁, c₁) =
        (fun z : SwIdx d L N hd × Bool => if z.2 then portB z.1 else portA z.1)
        (eSw.symm j₂, c₂) := by
      apply eV.injective
      cases c₁ <;> cases c₂ <;> simpa [aF, bF] using h
    have hpair := ports_injective (L := L) (N := N) hL hd h'
    have hj : j₁ = j₂ := eSw.symm.injective (congrArg Prod.fst hpair)
    have hc' : c₁ = c₂ := congrArg Prod.snd hpair
    exact Prod.ext hj hc'
  have hpF : ∀ j, 0 ≤ pF j ∧ pF j ≤ 1 := fun j => swProb_mem_Icc hβ hN hq0 hq1 (eSw.symm j)
  have hsubF : TF ⊆ PF := Finset.map_subset_map.mpr hsub
  let eCfg : (Fin nSw → Bool) ≃ SwCfg d L N hd := Equiv.arrowCongr eSw.symm (Equiv.refl Bool)
  have hperm_swap : ∀ (x y : VNet d L N),
      eV.permCongr (Equiv.swap x y) = Equiv.swap (eV x) (eV y) := by
    intro x y; ext z; obtain ⟨w, rfl⟩ := eV.surjective z
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.swap_apply_def]
    by_cases h1 : w = x
    · subst h1; simp
    · by_cases h2 : w = y
      · subst h2; simp [h1, eV.injective.ne h1]
      · simp [h1, h2, eV.injective.ne h1, eV.injective.ne h2]
  have hperm_one : eV.permCongr 1 = 1 := by ext z; simp
  have hperm_prod : ∀ (ls : List (Equiv.Perm (VNet d L N))),
      eV.permCongr ls.prod = (ls.map eV.permCongr).prod := by
    intro ls; induction ls with
    | nil => simp [hperm_one]
    | cons f tl ih => simp [Equiv.permCongr_mul, ih]
  have hnet : ∀ u : TothNet.Bits nSw,
      TothNet.net baseF aF bF u = eV.permCongr (netPerm hL hd hN (eCfg u)) := by
    intro u
    change baseF * ((List.finRange nSw).map (fun j =>
      if u j then Equiv.swap (aF j) (bF j) else 1)).prod = _
    rw [netPerm, Equiv.permCongr_mul]; congr 1
    have hsw := prod_swAtom_eq_swPerm hL hd (eCfg u)
      ((List.finRange nSw).map eSw.symm)
      ((List.nodup_finRange nSw).map eSw.symm.injective)
      (fun j => List.mem_map.mpr ⟨eSw j, List.mem_finRange _, eSw.symm_apply_apply j⟩)
    rw [← hsw, hperm_prod, List.map_map, List.map_map]; congr 1
    apply List.map_congr_left; intro j _
    change (if u j then Equiv.swap (eV (portA (eSw.symm j))) (eV (portB (eSw.symm j))) else 1) =
      eV.permCongr (swAtom (eCfg u) (eSw.symm j))
    unfold swAtom; dsimp only [eCfg]
    rw [Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply,
      Equiv.refl_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    cases hu : u j
    · simp only [Bool.false_eq_true, ite_false]; exact hperm_one.symm
    · simp only [ite_true]; exact (hperm_swap _ _).symm
  have hmass : ∀ u : TothNet.Bits nSw, TothNet.mass pF u = cfgMass β q (eCfg u) := by
    intro u; unfold TothNet.mass cfgMass
    exact Fintype.prod_equiv eSw.symm _ _ (fun j => by simp [eCfg, pF])
  have hhit : ∀ (u : TothNet.Bits nSw) (v : VNet d L N),
      TothNet.hit (TothNet.net baseF aF bF u) PF (eV v) = hitStep hL hd hN P (eCfg u) v := by
    intro u v
    unfold TothNet.hit hitStep
    congr 1; apply List.filter_congr; intro k _
    rw [hnet u, perm_conj_iterate]; simp [PF]
  have hnxt : ∀ (u : TothNet.Bits nSw) (v : VNet d L N),
      TothNet.nxt (TothNet.net baseF aF bF u) PF (eV v) = eV (nextPinV hL hd hN P (eCfg u) v) := by
    intro u v
    unfold TothNet.nxt nextPinV
    rw [hhit u v, hnet u, perm_conj_iterate]
  have himg : ∀ u : TothNet.Bits nSw,
      TF.image (TothNet.nxt (TothNet.net baseF aF bF u) PF) =
      (T_start.image (nextPinV hL hd hN P (eCfg u))).map eV.toEmbedding := by
    intro u; ext z
    simp only [TF, Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨nextPinV hL hd hN P (eCfg u) v, ⟨v, hv, rfl⟩, (hnxt u v).symm⟩
    · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨eV v, ⟨v, hv, rfl⟩, hnxt u v⟩
  have hsum_hit : ∀ u : TothNet.Bits nSw,
      ∑ i ∈ TF, TothNet.hit (TothNet.net baseF aF bF u) PF i =
      ∑ v ∈ T_start, hitStep hL hd hN P (eCfg u) v := by
    intro u; rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun v _ => hhit u v)
  let EF : TothNet.Bits nSw → Prop := fun u => E (eCfg u)
  let WF : Fin nV → TothNet.Bits nSw → ℝ := fun i u => W (eV.symm i) (eCfg u)
  have hEF_log : ∀ u₁ u₂,
      (∀ i ∈ TF, TothNet.logbook baseF aF bF PF i u₂ = TothNet.logbook baseF aF bF PF i u₁) →
      (EF u₂ ↔ EF u₁) := by
    intro u₁ u₂ hlog
    apply hE_eq (eCfg u₂) (eCfg u₁)
    · apply Finset.map_injective eV.toEmbedding
      rw [← himg u₂, ← himg u₁]
      apply Finset.image_congr; intro i hi
      exact (hit_eq_of_logbook hinj (hsubF hi) (hlog i hi)).2
    · rw [← hsum_hit u₂, ← hsum_hit u₁]
      apply Finset.sum_congr rfl; intro i hi
      exact (hit_eq_of_logbook hinj (hsubF hi) (hlog i hi)).1
  have hEF_flip : ∀ j u, 1 < (TothNet.readers baseF aF bF PF TF j u).card →
      (EF (TothNet.toggle j u) ↔ EF u) := by
    intro j u hcard
    have hd' : ∀ l, l ≠ j → TothNet.toggle j u l = u l := fun _ hl => TothNet.other hl
    apply hE_eq (eCfg (TothNet.toggle j u)) (eCfg u)
    · apply Finset.map_injective eV.toEmbedding
      rw [← himg (TothNet.toggle j u), ← himg u]
      exact TothNet.double hinj hsubF hd' hcard
    · rw [← hsum_hit (TothNet.toggle j u), ← hsum_hit u]
      exact sum_hit_double_eq hinj hsubF hd' hcard
  have hWF_nn : ∀ i ∈ TF, ∀ u, 0 ≤ WF i u := by
    intro i hi u
    rcases Finset.mem_map.mp hi with ⟨v, hv, rfl⟩
    simpa [WF] using hW_nn v hv (eCfg u)
  have hWF_log : ∀ i ∈ TF, ∀ u₁ u₂,
      TothNet.logbook baseF aF bF PF i u₂ = TothNet.logbook baseF aF bF PF i u₁ →
      WF i u₂ = WF i u₁ := by
    intro i hi u₁ u₂ hlog
    rcases Finset.mem_map.mp hi with ⟨v, hv, rfl⟩
    have hpair := hit_eq_of_logbook hinj (hsubF hi) hlog
    dsimp only [WF, Equiv.toEmbedding_apply]; rw [Equiv.symm_apply_apply]
    apply hW_eq v hv (eCfg u₂) (eCfg u₁)
    · exact eV.injective (by rw [← hnxt u₂ v, ← hnxt u₁ v]; exact hpair.2)
    · rw [← hhit u₂ v, ← hhit u₁ v]; exact hpair.1
  have hWF_lb : ∀ u, EF u → (∀ i ∈ TF, 0 < WF i u) ∧ c ≤ ∏ i ∈ TF, WF i u := by
    intro u hEu
    obtain ⟨hpos, hprod⟩ := hW_lb (eCfg u) hEu
    refine ⟨?_, ?_⟩
    · intro i hi; rcases Finset.mem_map.mp hi with ⟨v, hv, rfl⟩
      simpa [WF] using hpos v hv
    · rw [Finset.prod_map]
      refine hprod.trans (le_of_eq (Finset.prod_congr rfl (fun v _ => by simp [WF])))
  have hmain := tothNet_flip_invariant_prob_le hinj hsubF hpF EF hEF_log hEF_flip WF
    hWF_nn hWF_log hc hWF_lb
  have hLHS : cfgProb (L := L) (N := N) (hd := hd) β q E =
      ∑ u : TothNet.Bits nSw, if EF u then TothNet.mass pF u else 0 := by
    unfold cfgProb
    rw [← Equiv.sum_comp eCfg (fun ω => if E ω then cfgMass β q ω else 0)]
    exact Finset.sum_congr rfl (fun u _ => by rw [hmass u])
  have hRHS : (∏ i ∈ TF, ∑ u : TothNet.Bits nSw, TothNet.mass pF u * WF i u) =
      ∏ v ∈ T_start, cfgExp (L := L) (N := N) (hd := hd) β q (W v) := by
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl; intro v _
    unfold cfgExp
    rw [← Equiv.sum_comp eCfg (fun ω => cfgMass β q ω * W v ω)]
    exact Finset.sum_congr rfl (fun u _ => by simp [WF, hmass u])
  rw [hLHS, ← hRHS]
  exact hmain

/-- Factorization for simultaneous pin-hitting `(D5)`:
For ANY pin set `P`, ANY `T_start ⊆ P`, and ANY `Y ⊆ P`:
`P(∀ v ∈ T_start, nextPinV P v ∈ Y) ≤ ∏ v ∈ T_start, P(nextPinV P v ∈ Y)`. -/
theorem cfgProb_all_hit_le_prod {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P T_start Y : Finset (VNet d L N)) (hsub : T_start ⊆ P) :
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => ∀ v ∈ T_start, nextPinV hL hd hN P ω v ∈ Y) ≤
    ∏ v ∈ T_start, cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => nextPinV hL hd hN P ω v ∈ Y) := by
  let E : SwCfg d L N hd → Prop := fun ω => ∀ v ∈ T_start, nextPinV hL hd hN P ω v ∈ Y
  let W : VNet d L N → SwCfg d L N hd → ℝ := fun v ω =>
    if nextPinV hL hd hN P ω v ∈ Y then 1 else 0
  have hbound := cfgProb_flip_invariant_le hL hd hN hβ hq0 hq1 P T_start hsub E W
    (fun v _ ω => by dsimp only [W]; split_ifs <;> norm_num)
    (c := 1) zero_lt_one
    (fun ω hE => ⟨fun v hv => by simp [W, hE v hv],
      by rw [Finset.prod_eq_one (fun v hv => by simp [W, hE v hv])]⟩)
    (fun ω₁ ω₂ himg _ => by
      dsimp only [E]
      have h1 : (∀ v ∈ T_start, nextPinV hL hd hN P ω₁ v ∈ Y) ↔
          T_start.image (nextPinV hL hd hN P ω₁) ⊆ Y := Finset.image_subset_iff.symm
      have h2 : (∀ v ∈ T_start, nextPinV hL hd hN P ω₂ v ∈ Y) ↔
          T_start.image (nextPinV hL hd hN P ω₂) ⊆ Y := Finset.image_subset_iff.symm
      rw [h1, h2, himg])
    (fun v _ ω₁ ω₂ hnxt _ => by simp [W, hnxt])
  rw [inv_one, one_mul] at hbound
  refine hbound.trans (le_of_eq (Finset.prod_congr rfl (fun v _ => ?_)))
  unfold cfgExp cfgProb
  apply Finset.sum_congr rfl; intro ω _
  dsimp only [W]; split_ifs <;> simp

/-- Multi-path Gibbs tail bound `(D4)` on the finite layered torus:
For nonempty `A₀ ⊆ T₀`, `N_ent : ℕ`, `c ≥ 1`, with `n₀ := N_ent / A₀.card` and
`P := softPins ∪ testPins s₀ T₀`, the event that every `a ∈ A₀` hits `testPins s₀ T₀` and
`N_ent * (numLayers d N + 1) < ∑ a ∈ A₀, hitStep P ω (Sum.inl (s₀, a))` has probability bounded by
`c⁻¹ * ∏ a ∈ A₀, [P(hit T₀ from a) + (c - 1) * P(hit T₀ from a ∧ hitStep > n₀ * (S + 1))]`. -/
theorem cfgProb_total_hit_gt_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : Fin (numLayers d N)) (T₀ A₀ : Finset (Tor d L)) (hAT : A₀ ⊆ T₀)
    (N_ent : ℕ) {c : ℝ} (hc1 : 1 ≤ c) :
    let P := softPins d L N ∪ testPins s₀ T₀
    let S1 := numLayers d N + 1
    let n₀ := N_ent / A₀.card
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      (∀ a ∈ A₀, nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) ∧
      N_ent * S1 < ∑ a ∈ A₀, hitStep hL hd hN P ω (Sum.inl (s₀, a))) ≤
    c⁻¹ * ∏ a ∈ A₀,
      (cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) +
       (c - 1) * cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀ ∧
        n₀ * S1 < hitStep hL hd hN P ω (Sum.inl (s₀, a)))) := by
  intro P S1 n₀
  let T_start := testPins s₀ A₀
  have hsub : T_start ⊆ P :=
    (Finset.image_subset_image hAT).trans Finset.subset_union_right
  have hinj_emb : Function.Injective (fun a : Tor d L => (Sum.inl (s₀, a) : VNet d L N)) := by
    intro a b h; injection h with h'; exact (Prod.mk.inj h').2
  have hsum_eq : ∀ ω, ∑ v ∈ T_start, hitStep hL hd hN P ω v =
      ∑ a ∈ A₀, hitStep hL hd hN P ω (Sum.inl (s₀, a)) := fun ω =>
    Finset.sum_image (fun a _ b _ h => hinj_emb h)
  let E : SwCfg d L N hd → Prop := fun ω =>
    (∀ v ∈ T_start, nextPinV hL hd hN P ω v ∈ testPins s₀ T₀) ∧
    N_ent * S1 < ∑ v ∈ T_start, hitStep hL hd hN P ω v
  let W : VNet d L N → SwCfg d L N hd → ℝ := fun v ω =>
    if nextPinV hL hd hN P ω v ∈ testPins s₀ T₀ then
      if n₀ * S1 < hitStep hL hd hN P ω v then c else 1
    else 0
  have hc_pos : 0 < c := by linarith only [hc1]
  have hbound := cfgProb_flip_invariant_le hL hd hN hβ hq0 hq1 P T_start hsub E W
    (fun v _ ω => by dsimp only [W]; split_ifs <;> linarith only [hc1])
    hc_pos
    (fun ω hE => by
      have hpos : ∀ v ∈ T_start, 0 < W v ω := fun v hv => by
        dsimp only [W]; simp only [hE.1 v hv, ite_true]; split_ifs <;> linarith only [hc1]
      have hge1 : ∀ v ∈ T_start, 1 ≤ W v ω := fun v hv => by
        dsimp only [W]; simp only [hE.1 v hv, ite_true]; split_ifs <;> linarith only [hc1]
      -- Pigeonhole: `∑ v ∈ T_start, hitStep v > N_ent * S1 ≥ T_start.card * (n₀ * S1)`
      -- so some `v₀ ∈ T_start` satisfies `hitStep v₀ > n₀ * S1`!
      have hex : ∃ v₀ ∈ T_start, n₀ * S1 < hitStep hL hd hN P ω v₀ := by
        by_contra hno; push Not at hno
        have hle1 : ∑ v ∈ T_start, hitStep hL hd hN P ω v ≤ T_start.card * (n₀ * S1) := by
          calc ∑ v ∈ T_start, hitStep hL hd hN P ω v
              ≤ ∑ _v ∈ T_start, n₀ * S1 := Finset.sum_le_sum hno
            _ = T_start.card * (n₀ * S1) := by simp
        have hcard_eq : T_start.card = A₀.card := Finset.card_image_of_injective A₀ hinj_emb
        have hdiv : A₀.card * n₀ ≤ N_ent := Nat.mul_div_le N_ent A₀.card
        have hle2 : T_start.card * (n₀ * S1) ≤ N_ent * S1 := by
          rw [hcard_eq, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right S1 hdiv
        omega
      obtain ⟨v₀, hv₀, hgt⟩ := hex
      refine ⟨hpos, ?_⟩
      rw [← Finset.mul_prod_erase T_start (fun v => W v ω) hv₀]
      have hW0 : W v₀ ω = c := by simp [W, hE.1 v₀ hv₀, hgt]
      have hprod1 : 1 ≤ ∏ v ∈ T_start.erase v₀, W v ω := by
        have haux : ∀ s : Finset (VNet d L N), (∀ v ∈ s, (1 : ℝ) ≤ W v ω) → 1 ≤ ∏ v ∈ s, W v ω := by
          intro s; induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert x s hx ih =>
            intro h1; rw [Finset.prod_insert hx]
            have hx1 := h1 x (Finset.mem_insert_self x s)
            have hs1 := ih (fun v hv => h1 v (Finset.mem_insert_of_mem hv))
            nlinarith only [hx1, hs1]
        exact haux _ (fun v hv => hge1 v (Finset.mem_of_mem_erase hv))
      rw [hW0]
      nlinarith only [hc_pos, hprod1])
    (fun ω₁ ω₂ himg hsum => by
      dsimp only [E]
      have h1 : (∀ v ∈ T_start, nextPinV hL hd hN P ω₁ v ∈ testPins s₀ T₀) ↔
          T_start.image (nextPinV hL hd hN P ω₁) ⊆ testPins s₀ T₀ := Finset.image_subset_iff.symm
      have h2 : (∀ v ∈ T_start, nextPinV hL hd hN P ω₂ v ∈ testPins s₀ T₀) ↔
          T_start.image (nextPinV hL hd hN P ω₂) ⊆ testPins s₀ T₀ := Finset.image_subset_iff.symm
      rw [h1, h2, himg, hsum])
    (fun v _ ω₁ ω₂ hnxt hhit => by simp [W, hnxt, hhit])
  have hE_iff : ∀ ω, ((∀ a ∈ A₀, nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) ∧
      N_ent * S1 < ∑ a ∈ A₀, hitStep hL hd hN P ω (Sum.inl (s₀, a))) ↔ E ω := by
    intro ω; dsimp only [E]
    rw [← hsum_eq ω]
    have hfor : (∀ a ∈ A₀, nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) ↔
        (∀ v ∈ T_start, nextPinV hL hd hN P ω v ∈ testPins s₀ T₀) := by
      simp only [T_start, testPins, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
    exact and_congr hfor Iff.rfl
  have hLHS : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      (∀ a ∈ A₀, nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀) ∧
      N_ent * S1 < ∑ a ∈ A₀, hitStep hL hd hN P ω (Sum.inl (s₀, a))) =
      cfgProb (L := L) (N := N) (hd := hd) β q E := by
    unfold cfgProb
    exact Finset.sum_congr rfl (fun ω _ => ite_eq_ite_of_iff (hE_iff ω) (fun _ => rfl) (fun _ => rfl))
  rw [hLHS]
  refine hbound.trans (le_of_eq ?_)
  congr 1
  change ∏ v ∈ A₀.image (fun a : Tor d L => (Sum.inl (s₀, a) : VNet d L N)),
      cfgExp (L := L) (N := N) (hd := hd) β q (W v) = _
  rw [Finset.prod_image (fun a _ b _ h => hinj_emb h)]
  apply Finset.prod_congr rfl; intro a _
  unfold cfgExp cfgProb
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ω _
  dsimp only [W]
  by_cases h1 : nextPinV hL hd hN P ω (Sum.inl (s₀, a)) ∈ testPins s₀ T₀ <;>
    by_cases h2 : n₀ * S1 < hitStep hL hd hN P ω (Sum.inl (s₀, a))
  · simp [h1, h2]; ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

end LayeredBridge

end
end TothPRG
