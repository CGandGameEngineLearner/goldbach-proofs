import Conjectures.TriangleLogSaving.Gu02.Defs

open Finset
open scoped Classical

namespace ShiftR

private def satB (S : Finset ℕ) (e : ℕ) (T : Finset ℕ) :=
  ∀ x ∈ T, ∀ y ∈ S, x % e = y % e → y ∈ T

private theorem localB (S : Finset ℕ) (e : ℕ) (h : S.Nonempty) :
    ∃ W ⊆ S, (∀ x ∈ W, ∀ y ∈ W, x % e = y % e) ∧
      ∃ n : ℕ, S.card ≤ 2*n + W.card ∧ ∀ k ≤ n,
        ∃ P Q : Finset ℕ, P ⊆ S ∧ Q ⊆ S ∧ P.card = k ∧ Q.card = k ∧
          ∀ x ∈ P, ∀ y ∈ Q, x % e ≠ y % e := by
  let F := S.powerset.filter fun T => satB S e T ∧ 2*T.card ≤ S.card
  have h0 : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [satB], by simp⟩
  obtain ⟨T, ht, hm⟩ := F.exists_max_image card ⟨_, h0⟩
  obtain ⟨ht', hs, hc⟩ := mem_filter.mp ht
  have ts := mem_powerset.mp ht'
  have hu := card_sdiff_add_card_eq_card ts
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (S \ T).card by
    have := card_pos.mpr h
    omega)
  let W := S.filter fun x => x % e = a % e
  have ws : W ⊆ S := filter_subset _ _
  have wa : a ∈ W := mem_filter.mpr ⟨(mem_sdiff.mp ha).1, rfl⟩
  have tw : Disjoint T W := disjoint_left.mpr fun x hx hw =>
    (mem_sdiff.mp ha).2 (hs x hx a (ws wa) (mem_filter.mp hw).2)
  have sw : satB S e (T ∪ W) := by
    intro x hx y hy eq
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ (hs x hx y hy eq)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy, eq.symm.trans (mem_filter.mp hx).2⟩)
  have us : T ∪ W ⊆ S := union_subset ts ws
  have ce := card_union_of_disjoint tw
  have hl : S.card < 2*(T ∪ W).card := by
    by_contra! hh
    have := hm _ (mem_filter.mpr ⟨mem_powerset.mpr us, sw, hh⟩)
    have := card_pos.mpr (show W.Nonempty from ⟨a, wa⟩)
    omega
  refine ⟨W, ws, fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm, ?_⟩
  suffices ∃ U ⊆ S, satB S e U ∧ 2*U.card ≤ S.card ∧ S.card ≤ 2*U.card + W.card by
    obtain ⟨U, u, su, le, ge⟩ := this
    refine ⟨U.card, ge, fun k hk => ?_⟩
    obtain ⟨P, p, cp⟩ := exists_subset_card_eq hk
    have := card_sdiff_add_card_eq_card u
    obtain ⟨Q, q, cq⟩ := exists_subset_card_eq (show k ≤ (S \ U).card by omega)
    exact ⟨P, Q, p.trans u, q.trans sdiff_subset, cp, cq, fun x hx y hy eq =>
      (mem_sdiff.mp (q hy)).2 (su x (p hx) y (mem_sdiff.mp (q hy)).1 eq)⟩
  by_cases hT : S.card ≤ 2*T.card + W.card
  · exact ⟨T, ts, hs, hc, hT⟩
  have := card_sdiff_add_card_eq_card us
  refine ⟨S \ (T ∪ W), sdiff_subset, ?_, by omega, by omega⟩
  intro x hx y hy eq
  exact mem_sdiff.mpr ⟨hy, fun hy' =>
    (mem_sdiff.mp hx).2 (sw y hy' x (mem_sdiff.mp hx).1 eq.symm)⟩

private theorem allB (d e : ℕ) (he : d ∣ e) (R : Finset ℕ) :
    ∃ W ⊆ R, (∀ x ∈ W, ∀ y ∈ W, x % d = y % d → x % e = y % e) ∧
      ∃ n : ℕ, R.card ≤ 2*n + W.card ∧ ∀ k ≤ n,
        ∃ P Q : Finset ℕ, P ⊆ R ∧ Q ⊆ R ∧ P.card = k ∧ Q.card = k ∧ bal d e P Q := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
  rcases R.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · refine ⟨∅, by simp, by simp, 0, by simp, fun k hk => ⟨∅, ∅, ?_⟩⟩
    simp [bal, Nat.eq_zero_of_le_zero hk]
  let S := R.filter fun x => x % d = a % d
  let T := R \ S
  have sr : S ⊆ R := filter_subset _ _
  have tr : T ⊆ R := sdiff_subset
  have sa : a ∈ S := mem_filter.mpr ⟨ha, rfl⟩
  have sep : ∀ x ∈ S, ∀ y ∈ T, x % d ≠ y % d := by
    intro x hx y hy eq
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨tr hy, eq.symm.trans (mem_filter.mp hx).2⟩)
  have diff : ∀ x ∈ S, ∀ y ∈ T, x % e ≠ y % e := by
    intro x hx y hy eq
    apply sep x hx y hy
    simpa only [Nat.mod_mod_of_dvd _ he] using congrArg (· % d) eq
  have dis : ∀ {U V : Finset ℕ}, U ⊆ S → V ⊆ T → Disjoint U V :=
    fun {U V} u v => disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (v hy)).2 (u hx)
  obtain ⟨W,w,hw,n,hn,fn⟩ := localB S e ⟨a,sa⟩
  obtain ⟨Z,z,hz,l,hl,fl⟩ := ih T ⟨tr, fun sub => (mem_sdiff.mp (sub ha)).2 sa⟩
  refine ⟨W ∪ Z, union_subset (w.trans sr) (z.trans tr), ?_, n+l, ?_, ?_⟩
  · intro x hx y hy eq
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hw x hx y hy
    · exact (sep x (w hx) y (z hy) eq).elim
    · exact (sep y (w hy) x (z hx) eq.symm).elim
    · exact hz x hx y hy eq
  · rw [card_union_of_disjoint (dis w z)]
    have : T.card + S.card = R.card := card_sdiff_add_card_eq_card sr
    omega
  intro k hk
  obtain ⟨P,Q,p,q,cp,cq,b⟩ := fn (min k n) (by omega)
  obtain ⟨U,V,u,v,cu,cv,c⟩ := fl (k-n) (by omega)
  refine ⟨P ∪ U, Q ∪ V, union_subset (p.trans sr) (u.trans tr),
    union_subset (q.trans sr) (v.trans tr), ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint (dis p u)]
    omega
  · rw [card_union_of_disjoint (dis q v)]
    omega
  · intro i hi
    have single (D : Finset ℕ) (sub : D ⊆ S) :
        (D.filter fun x => x % d = i) = if a % d = i then D else ∅ := by
      ext x
      by_cases h : x ∈ D
      · simp [h, (mem_filter.mp (sub h)).2, apply_ite (x ∈ ·)]
      · split <;> simp [h]
    rw [filter_union, filter_union, card_union_of_disjoint
      (dis ((filter_subset _ _).trans p) ((filter_subset _ _).trans u)),
      card_union_of_disjoint (dis ((filter_subset _ _).trans q) ((filter_subset _ _).trans v)),
      c.1 i hi, single P p, single Q q]
    split <;> simp [cp, cq]
  intro x hx y hy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact b x hx y hy
  · exact diff x (p hx) y (v hy)
  · exact (diff y (q hy) x (u hx)).symm
  · exact c.2 x hx y hy

theorem balance (R : Finset ℕ) (d e k : ℕ) (hd : 0 < d) (he : d ∣ e)
    (hb : 4*k ≤ R.card) (hR : ∀ W : Finset ℕ, W ⊆ R →
      (∀ x ∈ W, ∀ y ∈ W, x % d = y % d → x % e = y % e) → 2*W.card ≤ R.card) :
    ∃ P Q : Finset ℕ, P ⊆ R ∧ Q ⊆ R ∧ Disjoint P Q ∧ P.card = k ∧ Q.card = k ∧ bal d e P Q := by
  obtain ⟨W,w,hw,n,hn,f⟩ := allB d e he R
  have := hR W w hw
  have : 4*k < R.card + d := Nat.lt_of_le_of_lt hb (Nat.lt_add_of_pos_right hd)
  obtain ⟨P,Q,p,q,cp,cq,b⟩ := f k (by omega)
  exact ⟨P,Q,p,q,disjoint_left.mpr fun x hx hy => b.2 x hx x hy rfl,cp,cq,b⟩

end ShiftR
