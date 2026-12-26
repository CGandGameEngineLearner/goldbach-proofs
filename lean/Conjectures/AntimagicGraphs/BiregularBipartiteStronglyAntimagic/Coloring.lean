import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Incidence

/-! Consecutive ranks on each orbit of a permutation. The jump closing an
orbit is placed at a point of minimum priority. -/
namespace BAM.Close

open Finset Function

variable {Y : Type}

def Ranked [Fintype Y] (z : Y → ℕ) : Prop :=
  Function.Injective z ∧ ∀ y, 1 ≤ z y ∧ z y ≤ Fintype.card Y

structure Chunk (σ : Equiv.Perm Y) (p : Y → ℕ) (S : Finset Y) (z : Y → ℕ) : Prop where
  inj : Set.InjOn z ↑S
  bounds : ∀ y ∈ S, 1 ≤ z y ∧ z y ≤ S.card
  jump : ∀ y ∈ S, z (σ y) ≤ z y + 1
  mass : ∀ k, ∑ y ∈ S with k ≤ p y, z y ≤ ∑ y ∈ S with k ≤ p y, z (σ y)

variable [DecidableEq Y]

lemma stable {σ : Equiv.Perm Y} {S : Finset Y} (h : ∀ y ∈ S, σ y ∈ S) :
    S.image σ = S := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact h x hx
  · rw [card_image_of_injective _ σ.injective]

lemma orbit_chunk [Fintype Y] (σ : Equiv.Perm Y) (p : Y → ℕ) (S : Finset Y)
    (hs : ∀ y ∈ S, σ y ∈ S) (hne : S.Nonempty) :
    ∃ T : Finset Y, T.Nonempty ∧ T ⊆ S ∧ (∀ y ∈ T, σ y ∈ T) ∧ ∃ z, Chunk σ p T z := by
  obtain ⟨x, hx, hm⟩ := exists_min_image S p hne
  let d := minimalPeriod σ (σ x)
  have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts _)
  let f : Fin d → Y := fun i => σ^[i.val] (σ x)
  have hi : Injective f := by
    intro i j he
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp he)
  let T := univ.image f
  have ht : T.card = d := by rw [show T = univ.image f from rfl, card_image_of_injective _ hi,
      card_univ, Fintype.card_fin]
  have hsub : T ⊆ S := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    suffices ∀ n, σ^[n] (σ x) ∈ S from this i.val
    intro n
    induction n with
    | zero => exact hs x hx
    | succ n ih => rw [iterate_succ_apply']; exact hs _ ih
  have hlast (i : Fin d) (he : i.val + 1 = d) : f i = x := by
    apply σ.injective
    rw [show f i = σ^[i.val] (σ x) from rfl, ← iterate_succ_apply' σ i.val (σ x), show i.val.succ = d from he]
    exact iterate_minimalPeriod
  have htx : x ∈ T := by
    exact mem_image.mpr ⟨⟨d-1, by omega⟩, mem_univ _, hlast _ (by dsimp; omega)⟩
  have hf₀ : f ⟨0, hd⟩ = σ x := rfl
  have hfs (i : Fin d) (hl : i.val + 1 < d) : f ⟨i.val + 1,hl⟩ = σ (f i) :=
    iterate_succ_apply' _ _ _
  have hstable : ∀ y ∈ T, σ y ∈ T := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    by_cases hl : i.val + 1 < d
    · exact mem_image.mpr ⟨_, mem_univ _, hfs i hl⟩
    · rw [hlast i (by omega)]
      exact mem_image.mpr ⟨_, mem_univ _, hf₀⟩
  let z := Function.extend f (fun i => i.val + 1) (fun _ => 0)
  have hz (i : Fin d) : z (f i) = i.val + 1 := hi.extend_apply _ _ _
  have hnext (y : Y) (hy : y ∈ T) (hn : y ≠ x) : z (σ y) = z y + 1 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    have hl : i.val + 1 < d := by
      by_contra hh
      exact hn (hlast i (by omega))
    rw [← hfs i hl, hz, hz]
  refine ⟨T, ⟨x, htx⟩, hsub, hstable, z, ?_, ?_, ?_, ?_⟩
  · intro y hy w hw h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    rw [hz,hz] at h
    exact congrArg f (Fin.ext (Nat.succ.inj h))
  · intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    rw [hz, ht]
    omega
  · intro y hy
    by_cases h : y = x
    · rw [h, ← hf₀, hz]
      exact Nat.succ_le_succ (Nat.zero_le _)
    · exact (hnext y hy h).le
  · intro k
    by_cases hk : k ≤ p x
    · have hall : T.filter (fun y => k ≤ p y) = T :=
        filter_true_of_mem fun y hy => hk.trans (hm y (hsub hy))
      rw [hall]
      exact ((congrArg (fun A : Finset Y => ∑ y ∈ A, z y) (stable hstable).symm).trans
        (sum_image σ.injective.injOn)).le
    · apply sum_le_sum
      intro y hy
      obtain ⟨hy, hp⟩ := mem_filter.mp hy
      have hne : y ≠ x := fun he => hk (he ▸ hp)
      rw [hnext y hy hne]
      omega

lemma combine_chunks {σ : Equiv.Perm Y} {p : Y → ℕ} {A B : Finset Y} {f g : Y → ℕ}
    (hd : Disjoint A B) (ha : ∀ y ∈ A, σ y ∈ A) (hb : ∀ y ∈ B, σ y ∈ B)
    (hf : Chunk σ p A f) (hg : Chunk σ p B g) : ∃ z, Chunk σ p (A ∪ B) z := by
  let z := fun y => if y ∈ A then f y else g y + A.card
  have hz (y : Y) (hy : y ∈ A) : z y = f y := by simp [z, hy]
  have hu (y : Y) (hy : y ∈ B) : z y = g y + A.card := by
    simp [z, show y ∉ A from fun h => disjoint_left.mp hd h hy]
  have hlt (y : Y) (hy : y ∈ A) (w : Y) (hw : w ∈ B) : z y < z w := by
    rw [hz y hy, hu w hw]
    have hh := hf.bounds _ hy
    have hh' := hg.bounds _ hw
    omega
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro y hy w hw he
    rcases mem_union.mp hy with hy|hy <;> rcases mem_union.mp hw with hw|hw
    · rw [hz y hy, hz w hw] at he
      exact hf.inj hy hw he
    · exact ((hlt _ hy _ hw).ne he).elim
    · exact ((hlt _ hw _ hy).ne he.symm).elim
    · rw [hu y hy, hu w hw] at he
      exact hg.inj hy hw (Nat.add_right_cancel he)
  · intro y hy
    rw [card_union_of_disjoint hd]
    rcases mem_union.mp hy with hy|hy
    · rw [hz y hy]
      have := hf.bounds _ hy
      omega
    · rw [hu y hy]
      have := hg.bounds _ hy
      omega
  · intro y hy
    rcases mem_union.mp hy with hy|hy
    · rw [hz y hy, hz _ (ha _ hy)]
      exact hf.jump _ hy
    · rw [hu y hy, hu _ (hb _ hy)]
      have := hg.jump _ hy
      omega
  · intro k
    rw [filter_union, sum_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd),
      sum_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd)]
    apply Nat.add_le_add
    · refine le_trans (le_of_eq (sum_congr rfl fun y hy => hz y (mem_filter.mp hy).1)) ?_
      refine le_trans (hf.mass k) (le_of_eq (sum_congr rfl ?_))
      exact fun y hy => (hz _ (ha y (mem_filter.mp hy).1)).symm
    · rw [sum_congr rfl (fun y hy => hu y (mem_filter.mp hy).1)]
      have hh := Nat.add_le_add_right (hg.mass k)
        (∑ _ ∈ B.filter (fun y => k ≤ p y), A.card)
      rw [sum_add_distrib]
      refine le_trans hh (le_of_eq ?_)
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y hy => (hu _ (hb y (mem_filter.mp hy).1)).symm

lemma orbit_ranks [Fintype Y] (σ : Equiv.Perm Y) (p : Y → ℕ) :
    ∃ z : Y → ℕ, Ranked z ∧ (∀ y, z (σ y) ≤ z y + 1) ∧
      ∀ k, ∑ y with k ≤ p y, z y ≤ ∑ y with k ≤ p y, z (σ y) := by
  have aux (S : Finset Y) (hs : ∀ y ∈ S, σ y ∈ S) : ∃ z, Chunk σ p S z := by
    induction S using Finset.strongInductionOn
    · rename_i S ih
      by_cases hn : S.Nonempty
      · obtain ⟨T, ht, hsub, hst, f, hf⟩ := orbit_chunk σ p S hs hn
        have hlt : S \ T ⊂ S := by
          refine ⟨sdiff_subset, ?_⟩
          intro h
          obtain ⟨u, hu⟩ := ht
          exact (mem_sdiff.mp (h (hsub hu))).2 hu
        have hsb : ∀ y ∈ S \ T, σ y ∈ S \ T := by
          intro y hy
          obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
          refine mem_sdiff.mpr ⟨hs _ hy, ?_⟩
          intro h
          obtain ⟨t, ht, he⟩ := mem_image.mp ((stable hst).symm ▸ h : σ y ∈ T.image σ)
          exact hn (σ.injective he ▸ ht)
        obtain ⟨g, hg⟩ := ih _ hlt hsb
        have hh := combine_chunks (disjoint_left.mpr (fun _ ht h => (mem_sdiff.mp h).2 ht)) hst hsb hf hg
        rwa [union_sdiff_of_subset hsub] at hh
      · rw [not_nonempty_iff_eq_empty.mp hn]
        exact ⟨fun _ => 0, by constructor <;> simp⟩
  obtain ⟨z, hz⟩ := aux univ fun _ _ => mem_univ _
  exact ⟨z, ⟨Set.injOn_univ.mp (by simpa only [coe_univ] using hz.inj),
    fun y => by simpa using hz.bounds y (mem_univ _)⟩,
    fun y => hz.jump _ (mem_univ y), hz.mass⟩

end BAM.Close

/-! Greedy assignments of ranks with prescribed increments or a bound
on the sum of the rank and an individual penalty. -/
namespace BAM.Close

open Finset
variable {X : Type} [DecidableEq X]

structure Shifted (S : Finset X) (h : X → ℕ) (b : ℕ) (bad : Finset ℕ) (r : X → ℕ) : Prop where
  inj : Set.InjOn r ↑S
  distinct : Set.InjOn (fun x => r x - h x) ↑S
  bounds : ∀ x ∈ S, b < r x ∧ r x ≤ b + S.card + bad.card
  avoids : ∀ x ∈ S, r x - h x ∉ bad

lemma choose_shifted (S : Finset X) (h : X → ℕ) (b : ℕ) (bad : Finset ℕ)
    (hh : ∀ x ∈ S, h x ≤ b) : ∃ r, Shifted S h b bad r := by
  generalize he : S.card + bad.card = n
  induction n using Nat.strong_induction_on generalizing S b bad with
  | ind n ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx, hm⟩ := exists_max_image S h hS
      have hp := card_pos.mpr hS
      have hb := hh x hx
      let q := b + 1 - h x
      by_cases hq : q ∈ bad
      · have hc := card_erase_of_mem hq
        have hpos := card_pos.mpr (show bad.Nonempty from ⟨q,hq⟩)
        obtain ⟨r, hr⟩ := ih (S.card + (bad.erase q).card) (by omega) S
          (b+1) (bad.erase q) (fun z hz => (hh z hz).trans (by omega)) rfl
        refine ⟨r, hr.inj, hr.distinct, ?_, ?_⟩
        · intro y hy
          have := hr.bounds y hy
          omega
        · intro y hy hy'
          have hz := hr.bounds y hy
          have hl := hm y hy
          have hne : r y - h y ≠ q := by unfold q; omega
          exact hr.avoids y hy (mem_erase.mpr ⟨hne, hy'⟩)
      · have hc := card_erase_of_mem hx
        obtain ⟨r, hr⟩ := ih ((S.erase x).card + bad.card) (by omega) (S.erase x)
          (b+1) bad (fun z hz => (hh z (mem_of_mem_erase hz)).trans (by omega)) rfl
        let f : X → ℕ := fun y => if y = x then b+1 else r y
        have hfx : f x = b+1 := ite_eq_left rfl
        have hfy (y : X) (hy : y ≠ x) : f y = r y := ite_eq_right hy
        have hlt (y : X) (hy : y ∈ S) (hne : y ≠ x) :
            f x < f y ∧ f x - h x < f y - h y := by
          rw [hfx, hfy y hne]
          have hu := hr.bounds y (mem_erase.mpr ⟨hne,hy⟩)
          have hl := hm y hy
          omega
        refine ⟨f, ?_, ?_, ?_, ?_⟩
        · intro y hy z hz e
          by_cases hxy : y = x
          · subst y
            by_contra hn
            exact (hlt z hz (Ne.symm hn)).1.ne e
          by_cases hxz : z = x
          · subst z
            exact ((hlt y hy hxy).1.ne e.symm).elim
          rw [hfy _ hxy, hfy _ hxz] at e
          exact hr.inj (mem_erase.mpr ⟨hxy,hy⟩) (mem_erase.mpr ⟨hxz,hz⟩) e
        · intro y hy z hz e
          dsimp only at e
          by_cases hxy : y = x
          · subst y
            by_contra hn
            exact (hlt z hz (Ne.symm hn)).2.ne e
          by_cases hxz : z = x
          · subst z
            exact ((hlt y hy hxy).2.ne e.symm).elim
          rw [hfy _ hxy, hfy _ hxz] at e
          exact hr.distinct (mem_erase.mpr ⟨hxy,hy⟩) (mem_erase.mpr ⟨hxz,hz⟩) e
        · intro y hy
          by_cases hxy : y = x
          · rw [hxy, hfx]
            omega
          rw [hfy y hxy]
          have := hr.bounds y (mem_erase.mpr ⟨hxy,hy⟩)
          omega
        · intro y hy
          by_cases hxy : y = x
          · rw [hxy,hfx]
            exact hq
          rw [hfy y hxy]
          exact hr.avoids y (mem_erase.mpr ⟨hxy,hy⟩)
    · rw [not_nonempty_iff_eq_empty.mp hS]
      exact ⟨fun _ => 0, by constructor <;> simp⟩

lemma choose_low (S : Finset X) (d : X → ℕ) (Q : ℕ) (hc : S.card ≤ Q)
    (hs : ∑ x ∈ S, d x ≤ Q) :
    ∃ r : X → ℕ, Set.InjOn r ↑S ∧ ∀ x ∈ S,
      1 ≤ r x ∧ r x ≤ S.card ∧ r x + d x ≤ Q+1 := by
  induction S using Finset.strongInductionOn generalizing Q
  · rename_i S ih
    by_cases hn : S.Nonempty
    · obtain ⟨x, hx, hm⟩ := exists_max_image S d hn
      have hp := card_pos.mpr hn
      have hcard := card_erase_of_mem hx
      rw [← S.sum_erase_add d hx] at hs
      have hs' : ∑ y ∈ S.erase x, d y ≤ Q-1 := by
        by_cases h : d x = 0
        · have hh : ∑ y ∈ S.erase x, d y = 0 :=
            sum_eq_zero fun y hy => Nat.eq_zero_of_le_zero ((hm y (mem_of_mem_erase hy)).trans h.le)
          omega
        · omega
      obtain ⟨r, hi, hb⟩ := ih _ (erase_ssubset hx) (Q-1) (by omega) hs'
      let f := fun y => if y = x then 1 else r y + 1
      refine ⟨f, ?_, ?_⟩
      · intro y hy z hz he
        unfold f at he
        by_cases hy' : y = x
        · by_cases hz' : z = x
          · exact hy'.trans hz'.symm
          have := hb z (mem_erase.mpr ⟨hz',hz⟩)
          rw [ite_eq_left hy', ite_eq_right hz'] at he
          omega
        by_cases hz' : z = x
        · have := hb y (mem_erase.mpr ⟨hy',hy⟩)
          rw [ite_eq_right hy', ite_eq_left hz'] at he
          omega
        rw [ite_eq_right hy', ite_eq_right hz'] at he
        exact hi (mem_erase.mpr ⟨hy',hy⟩) (mem_erase.mpr ⟨hz',hz⟩) (Nat.succ.inj he)
      · intro y hy
        unfold f
        split
        · rename_i hy'
          subst y
          omega
        · rename_i hy'
          have := hb y (mem_erase.mpr ⟨hy',hy⟩)
          omega
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => 0, by simp⟩

lemma order_remaining (S : Finset X) (T : Finset ℕ) (a : X → ℤ)
    (hc : S.card = T.card) :
    ∃ r : X → ℕ, (∀ x ∈ S, r x ∈ T) ∧ Set.InjOn r ↑S ∧
      Set.InjOn (fun x => a x + (r x : ℤ)) ↑S := by
  induction S using Finset.strongInductionOn generalizing T
  · rename_i S ih
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx,hmax⟩ := exists_max_image S a hn
      have ht : T.Nonempty := card_pos.mp (hc ▸ card_pos.mpr hn)
      let n := T.max' ht
      have ht' : n ∈ T := max'_mem _ _
      obtain ⟨r, hr, hi, ha⟩ := ih _ (erase_ssubset hx) (T.erase n)
        (by rw [card_erase_of_mem hx, card_erase_of_mem ht', hc])
      let f : X → ℕ := fun y => if y = x then n else r y
      have hfx : f x = n := ite_eq_left rfl
      have hfy (y : X) (hy : y ≠ x) : f y = r y := ite_eq_right hy
      have hlt (y : X) (hy : y ∈ S) (hyx : y ≠ x) :
          f y < f x ∧ a y + (f y : ℤ) < a x + (f x : ℤ) := by
        obtain ⟨hneq,hh⟩ := mem_erase.mp (hr y (mem_erase.mpr ⟨hyx,hy⟩))
        have hle : r y ≤ n := le_max' T _ hh
        have hx' := hmax y hy
        rw [hfx,hfy y hyx]
        omega
      refine ⟨f, ?_, ?_, ?_⟩
      · intro y hy
        by_cases he : y = x
        · rwa [he,hfx]
        · rw [hfy _ he]
          exact mem_of_mem_erase (hr _ (mem_erase.mpr ⟨he,hy⟩))
      · intro y hy z hz e
        by_cases hxy : y = x
        · subst y
          by_contra hn
          exact (hlt z hz (Ne.symm hn)).1.ne e.symm
        by_cases hxz : z = x
        · subst z
          exact ((hlt y hy hxy).1.ne e).elim
        rw [hfy _ hxy, hfy _ hxz] at e
        exact hi (mem_erase.mpr ⟨hxy,hy⟩) (mem_erase.mpr ⟨hxz,hz⟩) e
      · intro y hy z hz e
        dsimp only at e
        by_cases hxy : y = x
        · subst y
          by_contra hn
          exact (hlt z hz (Ne.symm hn)).2.ne e.symm
        by_cases hxz : z = x
        · subst z
          exact ((hlt y hy hxy).2.ne e).elim
        rw [hfy _ hxy, hfy _ hxz] at e
        exact ha (mem_erase.mpr ⟨hxy,hy⟩) (mem_erase.mpr ⟨hxz,hz⟩) e
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => 0, by simp⟩

end BAM.Close

namespace BAM.Close

open Finset

variable {X Y : Type}

structure Placed (S : Finset Y) (n : ℕ) (z : Y → ℕ) : Prop where
  inj : Set.InjOn z ↑S
  bounds : ∀ y ∈ S, 1 ≤ z y ∧ z y ≤ n

lemma place_first [DecidableEq Y] (S : Finset Y) : ∃ z, Placed S S.card z := by
  obtain ⟨z,hz⟩ := choose_shifted S (fun _ => 0) 0 ∅ (fun _ _ => le_rfl)
  exact ⟨z, hz.inj, fun y hy => by simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hz.bounds _ hy⟩

namespace Placed

variable [DecidableEq Y] {S : Finset Y} {z : Y → ℕ} {m n : ℕ}

omit [DecidableEq Y] in
lemma mono (h : Placed S m z) (hle : m ≤ n) : Placed S n z :=
  ⟨h.inj, fun y hy => ⟨(h.bounds y hy).1, (h.bounds y hy).2.trans hle⟩⟩

lemma extend (h : Placed S n z) {T : Finset Y} (hst : S ⊆ T) (ht : T.card = n)
    (a : Y → ℤ) : ∃ f, Placed T n f ∧ (∀ y ∈ S, f y = z y) ∧
      Set.InjOn (fun y => a y + (f y : ℤ)) ↑(T \ S) := by
  have sub : S.image z ⊆ Icc 1 n := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact mem_Icc.mpr (h.bounds y hy)
  have hc : (T \ S).card = (Icc 1 n \ S.image z).card := by
    rw [card_sdiff_of_subset hst, card_sdiff_of_subset sub, card_image_of_injOn h.inj,
      Nat.card_Icc, ht]
    omega
  obtain ⟨g, hg, gi, ga⟩ := order_remaining _ _ a hc
  let f : Y → ℕ := fun y => if y ∈ S then z y else g y
  have hf (y : Y) (hy : y ∈ S) : f y = z y := ite_eq_left hy
  have hf' (y : Y) (hy : y ∉ S) : f y = g y := ite_eq_right hy
  have hne {x y : Y} (hx : x ∈ S) (hy : y ∈ T) (hy' : y ∉ S) : f x ≠ f y := by
    rw [hf _ hx, hf' _ hy']
    intro he
    exact (mem_sdiff.mp (hg y (mem_sdiff.mpr ⟨hy,hy'⟩))).2 (mem_image.mpr ⟨x,hx,he⟩)
  refine ⟨f, ⟨?_,?_⟩, hf, ?_⟩
  · intro x hx y hy he
    by_cases hx' : x ∈ S <;> by_cases hy' : y ∈ S
    · rw [hf _ hx', hf _ hy'] at he
      exact h.inj hx' hy' he
    · exact (hne hx' hy hy' he).elim
    · exact (hne hy' hx hx' he.symm).elim
    · rw [hf' _ hx', hf' _ hy'] at he
      exact gi (mem_sdiff.mpr ⟨hx,hx'⟩) (mem_sdiff.mpr ⟨hy,hy'⟩) he
  · intro y hy
    by_cases hy' : y ∈ S
    · rw [hf _ hy']
      exact h.bounds _ hy'
    · rw [hf' _ hy']
      exact mem_Icc.mp (mem_sdiff.mp (hg y (mem_sdiff.mpr ⟨hy,hy'⟩))).1
  · intro x hx y hy he
    dsimp only at he
    rw [hf' _ (mem_sdiff.mp hx).2, hf' _ (mem_sdiff.mp hy).2] at he
    exact ga hx hy he

lemma complete [Fintype Y] (h : Placed S (Fintype.card Y) z) :
    ∃ f, Ranked f ∧ ∀ y ∈ S, f y = z y := by
  obtain ⟨f, hf, hh, _⟩ := h.extend (subset_univ _) card_univ (fun _ => 0)
  exact ⟨f, ⟨fun _ _ he => hf.inj (mem_univ _) (mem_univ _) he,
    fun y => hf.bounds y (mem_univ _)⟩, hh⟩

lemma attach (h : Placed S m z) {T : Finset X} (u : X → Y) (hu : Set.InjOn u ↑T)
    (hd : ∀ x ∈ T, u x ∉ S) (r : X → ℕ) (hr : Set.InjOn r ↑T)
    (hn : m ≤ n) (hb : ∀ x ∈ T, m < r x ∧ r x ≤ n) :
    ∃ f, Placed (S ∪ T.image u) n f ∧ (∀ y ∈ S, f y = z y) ∧
      (∀ x ∈ T, f (u x) = r x) := by
  let v : T → Y := fun x => u x
  have hv : Function.Injective v := fun x y he => Subtype.ext (hu x.property y.property he)
  let f : Y → ℕ := Function.extend v (fun x => r x) z
  have hf (y : Y) (hy : y ∈ S) : f y = z y := by
    apply Function.extend_apply'
    rintro ⟨x,hx⟩
    exact hd x x.property (by change v x ∈ S; rw [hx]; exact hy)
  have hf' (x : X) (hx : x ∈ T) : f (u x) = r x := hv.extend_apply _ _ ⟨x,hx⟩
  have hlt (y : Y) (hy : y ∈ S) (x : X) (hx : x ∈ T) : f y < f (u x) := by
    rw [hf _ hy, hf' _ hx]
    exact (h.bounds _ hy).2.trans_lt (hb _ hx).1
  refine ⟨f, ⟨?_,?_⟩, hf, hf'⟩
  · intro x hx y hy e
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · rw [hf _ hx, hf _ hy] at e
      exact h.inj hx hy e
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact ((hlt x hx j hj).ne e).elim
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ((hlt y hy i hi).ne e.symm).elim
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      rw [hf' _ hi, hf' _ hj] at e
      exact congrArg u (hr hi hj e)
  · intro y hy
    rcases mem_union.mp hy with hy|hy
    · rw [hf _ hy]
      exact (h.mono hn).bounds _ hy
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [hf' _ hx]
      have := hb _ hx
      omega

end Placed
end BAM.Close

/-! A grouping lemma for the two retained matchings in Li, Section 2.
Maximize the vertices in groups of two or three. A leftover vertex can
join a small group or split a triple incident with it. -/

namespace BAM.Close

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

def cell (f : X → X) (z : X) := univ.filter fun x => f x = z

lemma mem_cell {f : X → X} {x z : X} : x ∈ cell f z ↔ f x = z := by simp [cell]

def joined (f : X → X) (x : X) : Prop := ∃ y, y ≠ x ∧ f y = f x

def GoodGroups (R : X → X → Prop) (f : X → X) : Prop :=
  (∀ z, (cell f z).card ≤ 3) ∧ (∀ x, joined f x → ∃ y, R x y ∧ f y = f x)

def relocate (f : X → X) (u z : X) (x : X) := if x = u then z else f x

lemma cap_relocate {f : X → X} (hf : ∀ z, (cell f z).card ≤ 3) (u : X) {v : X}
    (hv : (cell f v).card ≤ 2) : ∀ z, (cell (relocate f u v) z).card ≤ 3 := by
  intro z
  by_cases he : z = v
  · subst z
    have hs : cell (relocate f u v) v ⊆ insert u (cell f v) := by
      intro x hx
      by_cases h : x = u
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert.mpr (Or.inr (mem_cell.mpr (by
          simpa [relocate, h] using mem_cell.mp hx)))
    have h := (card_le_card hs).trans (card_insert_le u _)
    omega
  · refine (card_le_card ?_).trans (hf z)
    intro x hx
    have h := mem_cell.mp hx
    unfold relocate at h
    split at h
    · exact (he h.symm).elim
    · exact mem_cell.mpr h

variable {R : X → X → Prop} {f : X → X} {u v : X}

lemma split_triple
    (hsym : ∀ ⦃x y⦄, R x y → R y x)
    (hir : ∀ ⦃x⦄, ¬ R x x)
    (hdeg : ∀ ⦃x y z w⦄, R x y → R x z → R x w → y = z ∨ y = w ∨ z = w)
    (hf : GoodGroups R f) (hu : f u ≠ f v) (huv : R u v)
    (hc : (cell f (f v)).card = 3) {x : X} (hx : f x = f v) (hxv : x ≠ v) :
    ∃ y, y ≠ v ∧ R x y ∧ f y = f x := by
  have hlt : ({v,x} : Finset X).card < (cell f (f v)).card := by
    rw [hc]
    simp [hxv.symm]
  obtain ⟨y, hy, hny⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hyv : y ≠ v := fun he => hny (by simp [he])
  have hyx : y ≠ x := fun he => hny (by simp [he])
  have hfy := mem_cell.mp hy
  have ht : cell f (f v) = {v,x,y} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact mem_cell.mpr rfl
      · exact mem_cell.mpr hx
      · exact hy
    · rw [hc]
      simp [hxv.symm, hyv.symm, hyx.symm]
  refine ⟨y, hyv, ?_, hfy.trans hx.symm⟩
  by_contra hxy
  have hvx : R v x := by
    obtain ⟨z, hz, he⟩ := hf.2 x ⟨v, hxv.symm, hx.symm⟩
    have hz' : z ∈ cell f (f v) := mem_cell.mpr (he.trans hx)
    rw [ht] at hz'
    simp only [mem_insert, mem_singleton] at hz'
    rcases hz' with rfl|rfl|rfl
    · exact hsym hz
    · exact (hir hz).elim
    · exact (hxy hz).elim
  have hvy : R v y := by
    obtain ⟨z, hz, he⟩ := hf.2 y ⟨v, hyv.symm, hfy.symm⟩
    have hz' : z ∈ cell f (f v) := mem_cell.mpr (he.trans hfy)
    rw [ht] at hz'
    simp only [mem_insert, mem_singleton] at hz'
    rcases hz' with rfl|rfl|rfl
    · exact hsym hz
    · exact (hxy (hsym hz)).elim
    · exact (hir hz).elim
  rcases hdeg (hsym huv) hvx hvy with e|e|e
  · exact hu ((congrArg f e).trans hx)
  · exact hu ((congrArg f e).trans hfy)
  · exact hyx e.symm

lemma enlarge
    (hsym : ∀ ⦃x y⦄, R x y → R y x)
    (hir : ∀ ⦃x⦄, ¬ R x x)
    (hdeg : ∀ ⦃x y z w⦄, R x y → R x z → R x w → y = z ∨ y = w ∨ z = w)
    (hf : GoodGroups R f) (hu : ¬ joined f u) (huv : R u v) :
    ∃ g, GoodGroups R g ∧ joined g u ∧ ∀ x, joined f x → joined g x := by
  have hne : u ≠ v := fun h => hir (h ▸ huv)
  have hiso {x : X} (h : x ≠ u) : f x ≠ f u := fun e => hu ⟨x, h, e⟩
  have hfv := hiso hne.symm
  suffices ∃ g, (∀ z, (cell g z).card ≤ 3) ∧ g u = g v ∧
      ∀ x, x ≠ u → x ≠ v →
        (joined f x → ∃ y, R x y ∧ g y = g x) ∧ (joined g x → joined f x) by
    obtain ⟨g, hg, he, hsafe⟩ := this
    have hgood (x : X) (hx : joined g x ∨ joined f x) : ∃ y, R x y ∧ g y = g x := by
      by_cases hxu : x = u
      · subst x
        exact ⟨v, huv, he.symm⟩
      by_cases hxv : x = v
      · subst x
        exact ⟨u, hsym huv, he⟩
      exact (hsafe x hxu hxv).1 (hx.elim (hsafe x hxu hxv).2 id)
    refine ⟨g, ⟨hg, fun x h => hgood x (Or.inl h)⟩, ⟨v, hne.symm, he.symm⟩, ?_⟩
    intro x hx
    obtain ⟨y, hxy, hy⟩ := hgood x (Or.inr hx)
    exact ⟨y, fun e => hir (e ▸ hxy), hy⟩
  by_cases hc : (cell f (f v)).card ≤ 2
  · refine ⟨relocate f u (f v), cap_relocate hf.1 u hc, by simp [relocate, hne.symm], ?_⟩
    intro x hxu hxv
    constructor
    · intro h
      obtain ⟨y, hr, he⟩ := hf.2 x h
      have hy : y ≠ u := fun e => hiso hxu (he.symm.trans (congrArg f e))
      exact ⟨y, hr, by simp [relocate, hy, hxu, he]⟩
    · rintro ⟨y, hy, he⟩
      by_cases h : y = u
      · subst y
        exact ⟨v, hxv.symm, by simpa [relocate, hxu] using he⟩
      · exact ⟨y, hy, by simpa [relocate, hxu, h] using he⟩
  · have hcu : (cell f (f u)).card ≤ 2 := by
      have hh : cell f (f u) ⊆ {u} := by
        intro x hx
        exact mem_singleton.mpr (by_contra fun e => hiso e (mem_cell.mp hx))
      exact (card_le_card hh).trans (by simp)
    have hcv : (cell f (f v)).card = 3 := by have := hf.1 (f v); omega
    refine ⟨relocate f v (f u), cap_relocate hf.1 v hcu, by simp [relocate, hne], ?_⟩
    intro x hxu hxv
    constructor
    · intro h
      by_cases hh : f x = f v
      · obtain ⟨y, hy, hr, he⟩ := split_triple hsym hir hdeg hf hfv.symm huv hcv hh hxv
        exact ⟨y, hr, by simp [relocate, hy, hxv, he]⟩
      · obtain ⟨y, hr, he⟩ := hf.2 x h
        have hy : y ≠ v := fun e => hh (he.symm.trans (congrArg f e))
        exact ⟨y, hr, by simp [relocate, hy, hxv, he]⟩
    · rintro ⟨y, hy, he⟩
      by_cases h : y = v
      · subst y
        exact (hiso hxu (by simpa [relocate, hxv] using he.symm)).elim
      · exact ⟨y, hy, by simpa [relocate, hxv, h] using he⟩

lemma make_groups
    (hsym : ∀ ⦃x y⦄, R x y → R y x)
    (hir : ∀ ⦃x⦄, ¬ R x x)
    (hdeg : ∀ ⦃x y z w⦄, R x y → R x z → R x w → y = z ∨ y = w ∨ z = w) :
    ∃ f : X → X, (∀ z, (cell f z).card ≤ 3) ∧
      ∀ x y, R x y → ∃ z, R x z ∧ f z = f x := by
  classical
  let S := univ.filter (GoodGroups R)
  let covered := fun f : X → X => univ.filter (joined f)
  have hi : id ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro z
      have hz : cell id z = {z} := by ext; simp [cell]
      rw [hz]
      simp
    · rintro x ⟨y, h, he⟩
      exact (h he).elim
  obtain ⟨f, hf, hm⟩ := exists_max_image S (fun f => (covered f).card) ⟨id, hi⟩
  have hf' := (mem_filter.mp hf).2
  refine ⟨f, hf'.1, ?_⟩
  intro x y hxy
  apply hf'.2
  by_contra hh
  obtain ⟨g, hg, hu, hsub⟩ := enlarge hsym hir hdeg hf' hh hxy
  have hs : covered f ⊂ covered g := by
    constructor
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _, hsub z (mem_filter.mp hz).2⟩
    · intro hs
      exact hh (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ _, hu⟩))).2
  exact (hm g (mem_filter.mpr ⟨mem_univ _, hg⟩)).not_gt (card_lt_card hs)

end BAM.Close

namespace BAM.Close

open Finset

variable {X Y E : Type} [Fintype E]
    [DecidableEq X] [DecidableEq Y] {s : ℕ}

structure Paint (B : Board X Y E s (s+1)) where
  c : E → ℕ
  le : ∀ e, c e ≤ s
  left : ∀ {e e'}, B.L e = B.L e' → c e = c e' → e = e'
  right : ∀ {e e'}, B.R e = B.R e' → c e = c e' → e = e'

lemma initial [Fintype X] [Fintype Y] (B : Board X Y E s (s+1)) : Nonempty (Paint B) := by
  obtain ⟨j, hj, hk⟩ := bip_factors B.L B.R (s+1)
    (fun x => (B.left_deg x).le.trans (Nat.le_succ s)) (fun y => (B.right_deg y).le)
  exact ⟨⟨fun e => (j e).val, fun e => Nat.le_of_lt_succ (j e).isLt,
    fun h h' => hj (Prod.ext h (Fin.ext h')),
    fun h h' => hk (Prod.ext h (Fin.ext h'))⟩⟩

namespace Paint

variable {B : Board X Y E s (s+1)} (P : Paint B)

def seen (x : X) := (univ.filter fun e => B.L e = x).image P.c

lemma seen_mem (x : X) (n : ℕ) : n ∈ P.seen x ↔ ∃ e, B.L e = x ∧ P.c e = n := by
  simp [seen]

lemma seen_card (x : X) : (P.seen x).card = s := by
  rw [seen, card_image_of_injOn, B.left_deg]
  intro e he e' he' h
  exact P.left ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) h

lemma seen_sub (x : X) : P.seen x ⊆ range (s+1) := by
  intro n hn
  obtain ⟨e, _, rfl⟩ := (P.seen_mem x n).mp hn
  exact mem_range.mpr (Nat.lt_succ_of_le (P.le _))

lemma hole_exists (x : X) : ∃ n, range (s+1) \ P.seen x = {n} := by
  apply card_eq_one.mp
  rw [card_sdiff_of_subset (P.seen_sub x), P.seen_card, card_range]
  omega

noncomputable def hole (x : X) : ℕ := (P.hole_exists x).choose

lemma hole_iff (x : X) (n : ℕ) :
    P.hole x = n ↔ n ≤ s ∧ n ∉ P.seen x := by
  rw [hole, eq_comm, ← mem_singleton, ← (P.hole_exists x).choose_spec,
    mem_sdiff, mem_range, Nat.lt_succ_iff]

lemma hole_le (x : X) : P.hole x ≤ s := ((P.hole_iff _ _).mp rfl).1

lemma hole_ne (e : E) : P.hole (B.L e) ≠ P.c e := by
  intro he
  exact ((P.hole_iff _ _).mp he).2 ((P.seen_mem _ _).mpr ⟨e, rfl, rfl⟩)

lemma seen_iff (x : X) {n : ℕ} (hn : n ≤ s) : n ∈ P.seen x ↔ P.hole x ≠ n := by
  rw [Ne, P.hole_iff]
  simp [hn]

lemma right_exists (y : Y) {n : ℕ} (hn : n ≤ s) : ∃ e, B.R e = y ∧ P.c e = n := by
  have he : (univ.filter fun e => B.R e = y).image P.c = range (s+1) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨e, _, rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.lt_succ_of_le (P.le _))
    · rw [card_range, card_image_of_injOn, B.right_deg]
      intro e he e' he' h
      exact P.right ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) h
  have hmem : n ∈ (univ.filter fun e => B.R e = y).image P.c := by
    rw [he, mem_range]
    omega
  simpa using hmem

variable [Nonempty E]

noncomputable def edgeL (n : ℕ) (x : X) : E :=
  if h : n ∈ P.seen x then ((P.seen_mem x n).mp h).choose else Classical.arbitrary E

noncomputable def edgeR (n : ℕ) (y : Y) : E :=
  if h : n ≤ s then (P.right_exists y h).choose else Classical.arbitrary E

noncomputable def toY (n : ℕ) (x : X) := B.R (P.edgeL n x)
noncomputable def toX (n : ℕ) (y : Y) := B.L (P.edgeR n y)

lemma edgeL_spec {n : ℕ} {x : X} (hn : n ≤ s) (hx : P.hole x ≠ n) :
    B.L (P.edgeL n x) = x ∧ P.c (P.edgeL n x) = n := by
  have hh := (P.seen_iff x hn).mpr hx
  rw [edgeL, dite_eq_left hh]
  exact ((P.seen_mem x n).mp hh).choose_spec

lemma edgeR_spec {n : ℕ} (hn : n ≤ s) (y : Y) :
    B.R (P.edgeR n y) = y ∧ P.c (P.edgeR n y) = n := by
  rw [edgeR, dite_eq_left hn]
  exact (P.right_exists y hn).choose_spec

lemma hole_toX {n : ℕ} (hn : n ≤ s) (y : Y) : P.hole (P.toX n y) ≠ n := by
  have hh := P.hole_ne (P.edgeR n y)
  rw [(P.edgeR_spec hn y).2] at hh
  exact hh

lemma toX_toY {n : ℕ} {x : X} (hn : n ≤ s) (hx : P.hole x ≠ n) :
    P.toX n (P.toY n x) = x := by
  have h := P.edgeR_spec hn (P.toY n x)
  have k := P.edgeL_spec hn hx
  exact (congrArg B.L (P.right h.1 (h.2.trans k.2.symm))).trans k.1

lemma toY_toX {n : ℕ} (hn : n ≤ s) (y : Y) : P.toY n (P.toX n y) = y := by
  have h := P.edgeL_spec hn (P.hole_toX hn y)
  have k := P.edgeR_spec hn y
  exact (congrArg B.R (P.left h.1 (h.2.trans k.2.symm))).trans k.1

lemma toX_inj {n : ℕ} (hn : n ≤ s) : Function.Injective (P.toX n) :=
  Function.LeftInverse.injective (fun y => P.toY_toX hn y)

lemma toY_inj {n : ℕ} (hn : n ≤ s) {x x' : X} (hx : P.hole x ≠ n)
    (hx' : P.hole x' ≠ n) (he : P.toY n x = P.toY n x') : x = x' :=
  (P.toX_toY hn hx).symm.trans ((congrArg (P.toX n) he).trans (P.toX_toY hn hx'))

lemma different {a b : ℕ} {x : X} (ha : a ≤ s) (hb : b ≤ s)
    (hxa : P.hole x ≠ a) (hxb : P.hole x ≠ b) (hab : a ≠ b) :
    P.toY a x ≠ P.toY b x := by
  intro h
  have u := P.edgeL_spec ha hxa
  have v := P.edgeL_spec hb hxb
  have he := B.inj (u.1.trans v.1.symm) h
  exact hab (u.2.symm.trans ((congrArg P.c he).trans v.2))

variable [Fintype X]

noncomputable def missing (n : ℕ) := univ.filter fun x => P.hole x = n

omit [Nonempty E] in
lemma missing_mem {x : X} {n : ℕ} : x ∈ P.missing n ↔ P.hole x = n := by
  simp [missing]

lemma missing_card [Fintype Y] {n : ℕ} (hn : n ≤ s) :
    (P.missing n).card + Fintype.card Y = Fintype.card X := by
  have him : univ.image (P.toX n) = univ \ P.missing n := by
    ext x
    simp only [mem_sdiff, P.missing_mem, mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx
      exact P.hole_toX hn y
    · intro hx
      exact mem_image.mpr ⟨P.toY n x, mem_univ _, P.toX_toY hn hx⟩
  have h := card_sdiff_add_card_eq_card (subset_univ (P.missing n))
  rw [← him, card_image_of_injective _ (P.toX_inj hn), card_univ, card_univ] at h
  omega

end Paint

end BAM.Close

/-! Augment the uncolored graph by one edge from every internal vertex
to its group. The new left degree is s − 1, and the extra right degrees
are at most three. -/
namespace BAM.Close

open Finset

lemma card_subfilter {A : Type} (S : Finset A) (p : A → Prop) [DecidablePred p] :
    (univ.filter (fun i : S => p i)).card = (S.filter p).card := by
  rw [card_filter, card_filter]
  exact (sum_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl) (fun a => if p a then 1 else 0)).symm

lemma card_single {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p]
    (h : ∃ a, p a) (hi : ∀ ⦃a b⦄, p a → p b → a = b) :
    (univ.filter p).card = 1 := by
  obtain ⟨a, ha⟩ := h
  apply card_eq_one.mpr
  refine ⟨a, ?_⟩
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun hx => hi hx ha, fun h => h.symm ▸ ha⟩

namespace Paint
variable {X Y E : Type} [Fintype E] [DecidableEq X] [DecidableEq Y] {s : ℕ}
    {B : Board X Y E s (s+1)} (P : Paint B)

def rest : Finset E := univ.filter fun e => P.c e ≠ 0 ∧ P.c e ≠ 2

lemma mem_rest {e : E} : e ∈ P.rest ↔ P.c e ≠ 0 ∧ P.c e ≠ 2 := by simp [rest]

lemma card_rest (p : E → Prop) [DecidablePred p] :
    (P.rest.filter p).card +
      (univ.filter fun e => p e ∧ P.c e = 0).card +
      (univ.filter fun e => p e ∧ P.c e = 2).card =
    (univ.filter p).card := by
  rw [rest, filter_filter, card_filter, card_filter, card_filter, card_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : p e
  · by_cases h₀ : P.c e = 0
    · simp [h, h₀]
    · by_cases h₂ : P.c e = 2 <;> simp [h, h₀, h₂]
  · simp [h]

lemma card_colorL (x : X) {n : ℕ} (hn : n ≤ s) :
    (univ.filter (fun e => B.L e = x ∧ P.c e = n)).card =
      if P.hole x = n then 0 else 1 := by
  split
  · rename_i h
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp he
    exact P.hole_ne e (h₁ ▸ h₂ ▸ h)
  · rename_i h
    refine card_single _ ((P.seen_mem _ _).mp ((P.seen_iff x hn).mpr h)) ?_
    exact fun _ _ h₁ h₂ => P.left (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)

lemma card_colorR (y : Y) {n : ℕ} (hn : n ≤ s) :
    (univ.filter (fun e => B.R e = y ∧ P.c e = n)).card = 1 := by
  refine card_single _ (P.right_exists y hn) ?_
  exact fun _ _ h₁ h₂ => P.right (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)

variable [Fintype X]

noncomputable def inside : Finset X := univ.filter fun x => P.hole x ≠ 0 ∧ P.hole x ≠ 2

lemma inside_mem {x : X} : x ∈ P.inside ↔ P.hole x ≠ 0 ∧ P.hole x ≠ 2 := by
  simp [inside]

abbrev Aux := ↥P.rest ⊕ ↥P.inside

def leftEnd : P.Aux → X := Sum.elim (fun e : P.rest => B.L e) Subtype.val

def rightEnd (f : X → X) : P.Aux → Y ⊕ X :=
  Sum.elim (fun e : P.rest => .inl (B.R e)) (fun x : P.inside => .inr (f x))

lemma left_card (hs : 4 ≤ s) (x : X) :
    (univ.filter (fun u : P.Aux => P.leftEnd u = x)).card = s-1 := by
  unfold leftEnd
  rw [Far.sum_fiber, card_subfilter P.rest (fun e => B.L e = x),
    card_subfilter P.inside (fun z => z = x)]
  have he : P.inside.filter (fun z => z = x) = if x ∈ P.inside then {x} else ∅ := by
    ext z
    by_cases h : x ∈ P.inside
    · simp [h, and_iff_right_of_imp (show z = x → z ∈ P.inside from fun hh => hh.symm ▸ h)]
    · simp [h]
      exact fun hz e => h (e ▸ hz)
  have hh := P.card_rest (fun e => B.L e = x)
  rw [P.card_colorL x (Nat.zero_le _), P.card_colorL x (show 2 ≤ s by omega), B.left_deg] at hh
  simp only [he, P.inside_mem]
  split_ifs at hh ⊢ <;> simp only [card_empty, card_singleton] <;> omega

lemma right_card [Fintype Y] (hs : 4 ≤ s) (f : X → X) (hf : ∀ z, (cell f z).card ≤ 3) (y : Y ⊕ X) :
    (univ.filter (fun u : P.Aux => P.rightEnd f u = y)).card ≤ s-1 := by
  unfold rightEnd
  rw [Far.sum_fiber]
  cases y with
  | inl y =>
    simp only [Sum.inl.injEq, reduceCtorEq, filter_false, card_empty, Nat.add_zero]
    rw [card_subfilter P.rest (fun e => B.R e = y)]
    have hh := P.card_rest (fun e => B.R e = y)
    rw [P.card_colorR y (Nat.zero_le _), P.card_colorR y (show 2 ≤ s by omega), B.right_deg] at hh
    omega
  | inr x =>
    simp only [Sum.inr.injEq, reduceCtorEq, filter_false, card_empty, Nat.zero_add]
    rw [card_subfilter P.inside (fun z => f z = x)]
    have hh : P.inside.filter (fun z => f z = x) ⊆ cell f x :=
      fun z hz => mem_cell.mpr (mem_filter.mp hz).2
    exact (card_le_card hh).trans ((hf x).trans (by omega))

end Paint
end BAM.Close

namespace BAM.Close

open Finset

lemma full_color {A X : Type} [Fintype A] [DecidableEq X] {d : ℕ}
    (L : A → X) (j : A → Fin d) (hinj : Function.Injective fun i => (L i, j i))
    (x : X) (hx : (univ.filter (fun i => L i = x)).card = d) (r : Fin d) :
    ∃ i, L i = x ∧ j i = r := by
  have h : (univ.filter (fun i => L i = x)).image j = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn, hx, card_univ, Fintype.card_fin]
    intro a ha b hb he
    exact hinj (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he)
  have hr : r ∈ (univ.filter (fun i => L i = x)).image j := h.symm ▸ mem_univ _
  simpa using hr

def fresh {d : ℕ} (j : Fin d) : ℕ := if j.val = 0 then 1 else j.val + 2

lemma fresh_inj {d : ℕ} : Function.Injective (@fresh d) := by
  intro i j h
  apply Fin.ext
  unfold fresh at h
  split_ifs at h <;> omega

lemma fresh_lo {d : ℕ} (i : Fin d) : fresh i ≠ 0 ∧ fresh i ≠ 2 := by
  unfold fresh
  split <;> omega

namespace Paint

variable {X Y E : Type} [Fintype X] [Fintype E] [DecidableEq X] [DecidableEq Y]
    {s : ℕ} {B : Board X Y E s (s+1)} (P : Paint B)

variable [DecidableEq E]

def paintNew (j : P.Aux → Fin (s-1)) (e : E) : ℕ :=
  if h : e ∈ P.rest then fresh (j (.inl ⟨e,h⟩)) else P.c e

lemma collide (j : P.Aux → Fin (s-1)) {e e' : E} (he : P.paintNew j e = P.paintNew j e') :
    (∃ (h : e ∈ P.rest) (h' : e' ∈ P.rest),
      j (.inl ⟨e,h⟩) = j (.inl ⟨e',h'⟩)) ∨ P.c e = P.c e' := by
  unfold paintNew at he
  split at he <;> rename_i h <;> split at he <;> rename_i h'
  · exact Or.inl ⟨h, h', fresh_inj he⟩
  · exact (h' (P.mem_rest.mpr (he ▸ fresh_lo _))).elim
  · exact (h (P.mem_rest.mpr (he.symm ▸ fresh_lo _))).elim
  · exact Or.inr he

def recolor (f : X → X) (j : P.Aux → Fin (s-1))
    (hj : Function.Injective fun e => (P.leftEnd e, j e))
    (hk : Function.Injective fun e => (P.rightEnd f e, j e)) : Paint B where
  c := P.paintNew j
  le e := by
    unfold paintNew
    split
    · rename_i h
      have hh := (j (.inl ⟨e,h⟩)).isLt
      unfold fresh
      split <;> omega
    · exact P.le _
  left := by
    intro e e' h he
    rcases P.collide j he with ⟨he,he',hjj⟩|hjj
    · have hu : (Sum.inl ⟨e,he⟩ : P.Aux) = .inl ⟨e',he'⟩ := hj (Prod.ext h hjj)
      exact congrArg Subtype.val (Sum.inl.inj hu)
    · exact P.left h hjj
  right := by
    intro e e' h he
    rcases P.collide j he with ⟨he,he',hjj⟩|hjj
    · have hu : (Sum.inl ⟨e,he⟩ : P.Aux) = .inl ⟨e',he'⟩ :=
        hk (Prod.ext (congrArg Sum.inl h) hjj)
      exact congrArg Subtype.val (Sum.inl.inj hu)
    · exact P.right h hjj

lemma hole_one_dummy (hs : 4 ≤ s) (j : P.Aux → Fin (s-1))
    (hj : Function.Injective fun e => (P.leftEnd e, j e))
    (Q : Paint B) (hQ : Q.c = P.paintNew j) (x : X) (hx : Q.hole x = 1) :
    ∃ h : x ∈ P.inside, j (.inr ⟨x,h⟩) = (⟨0,by omega⟩ : Fin (s-1)) := by
  obtain ⟨e, he, hjj⟩ := full_color P.leftEnd j hj x (P.left_card hs x) ⟨0,by omega⟩
  cases e with
  | inl i =>
    have hne := Q.hole_ne i
    change B.L i = x at he
    rw [he, hx, hQ, paintNew, dite_eq_left i.property] at hne
    change 1 ≠ fresh (j (.inl i)) at hne
    rw [hjj] at hne
    exact (hne rfl).elim
  | inr z =>
    change (z : X) = x at he
    subst x
    exact ⟨z.property, hjj⟩

variable [Nonempty E]

lemma keep (j : P.Aux → Fin (s-1)) (Q : Paint B) (hQ : Q.c = P.paintNew j)
    {x : X} (hx : x ∈ P.inside) (hq : Q.hole x = 1)
    {n : ℕ} (hn : n ≤ s) (hn' : n = 0 ∨ n = 2) : Q.toY n x = P.toY n x := by
  obtain ⟨h₀, h₂⟩ := P.inside_mem.mp hx
  have hP := P.edgeL_spec hn (show P.hole x ≠ n by omega)
  have hQ' := Q.edgeL_spec hn (show Q.hole x ≠ n by omega)
  have hnr : P.edgeL n x ∉ P.rest := by
    intro he
    have hh := P.mem_rest.mp he
    omega
  have hh : Q.c (P.edgeL n x) = n := by
    rw [hQ, paintNew, dite_eq_right hnr, hP.2]
  exact congrArg B.R (Q.left (hQ'.1.trans hP.1.symm) (hQ'.2.trans hh.symm))

lemma repaint [Fintype Y] (hs : 4 ≤ s) (f : X → X) (hf : ∀ z, (cell f z).card ≤ 3) :
    ∃ Q : Paint B, (∀ x, Q.hole x = 1 → x ∈ P.inside ∧
      Q.toY 0 x = P.toY 0 x ∧ Q.toY 2 x = P.toY 2 x) ∧
      ∀ x z, Q.hole x = 1 → Q.hole z = 1 → f x = f z → x = z := by
  obtain ⟨j, hj, hk⟩ := bip_factors P.leftEnd (P.rightEnd f) (s-1)
    (fun x => (P.left_card hs x).le) (P.right_card hs f hf)
  let Q := P.recolor f j hj hk
  have h := P.hole_one_dummy hs j hj Q rfl
  refine ⟨Q, ?_, ?_⟩
  · intro x hx
    obtain ⟨hi, _⟩ := h x hx
    exact ⟨hi, P.keep j Q rfl hi hx (by omega) (.inl rfl),
      P.keep j Q rfl hi hx (by omega) (.inr rfl)⟩
  · intro x z hx hz he
    obtain ⟨hi, hij⟩ := h x hx
    obtain ⟨hz', hzj⟩ := h z hz
    have hu : (Sum.inr ⟨x,hi⟩ : P.Aux) = .inr ⟨z,hz'⟩ :=
      hk (Prod.ext (congrArg Sum.inr he) (hij.trans hzj.symm))
    exact congrArg Subtype.val (Sum.inr.inj hu)

end Paint
end BAM.Close

/-! A coloring in which no three consecutive arcs are indexed by vertices
missing color one. This also excludes a cycle of length two. -/
namespace BAM.Close

open Finset

namespace Paint

variable {X Y E : Type} [Fintype X] [Fintype E] [DecidableEq X] [DecidableEq Y]
    {s : ℕ} {B : Board X Y E s (s+1)} (P : Paint B) [Nonempty E]

def link (x y : X) : Prop :=
  x ∈ P.inside ∧ y ∈ P.inside ∧
    (P.toY 2 x = P.toY 0 y ∨ P.toY 0 x = P.toY 2 y)

lemma link_symm ⦃x y : X⦄ (h : P.link x y) : P.link y x :=
  ⟨h.2.1, h.1, h.2.2.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩

lemma link_ir (hs : 4 ≤ s) ⦃x : X⦄ : ¬ P.link x x := by
  rintro ⟨hx, _, hh⟩
  obtain ⟨h₀,h₂⟩ := P.inside_mem.mp hx
  have hn := P.different (by omega : 2 ≤ s) (by omega : 0 ≤ s) h₂ h₀ (by decide)
  exact hh.elim hn hn.symm

lemma link_degree (hs : 4 ≤ s) ⦃x y z w : X⦄ (hy : P.link x y) (hz : P.link x z)
    (hw : P.link x w) : y = z ∨ y = w ∨ z = w := by
  have h₀ {i j : X} (hi : P.link x i) (hj : P.link x j)
      (ha : P.toY 2 x = P.toY 0 i) (hb : P.toY 2 x = P.toY 0 j) : i = j :=
    P.toY_inj (Nat.zero_le s) (P.inside_mem.mp hi.2.1).1
      (P.inside_mem.mp hj.2.1).1 (ha.symm.trans hb)
  have h₂ {i j : X} (hi : P.link x i) (hj : P.link x j)
      (ha : P.toY 0 x = P.toY 2 i) (hb : P.toY 0 x = P.toY 2 j) : i = j :=
    P.toY_inj (show 2 ≤ s by omega) (P.inside_mem.mp hi.2.1).2
      (P.inside_mem.mp hj.2.1).2 (ha.symm.trans hb)
  rcases hy.2.2 with h|h <;> rcases hz.2.2 with k|k
  · exact Or.inl (h₀ hy hz h k)
  · rcases hw.2.2 with l|l
    · exact Or.inr (Or.inl (h₀ hy hw h l))
    · exact Or.inr (Or.inr (h₂ hz hw k l))
  · rcases hw.2.2 with l|l
    · exact Or.inr (Or.inr (h₀ hz hw k l))
    · exact Or.inr (Or.inl (h₂ hy hw h l))
  · exact Or.inl (h₂ hy hz h k)

def Short : Prop :=
  ∀ x y z, P.hole x = 1 → P.hole y = 1 → P.hole z = 1 →
    P.toY 2 x = P.toY 0 y → P.toY 2 y ≠ P.toY 0 z

lemma short_paint [DecidableEq E] [Fintype Y] (B : Board X Y E s (s+1)) (hs : 4 ≤ s) :
    ∃ Q : Paint B, Q.Short := by
  obtain ⟨P⟩ := initial B
  obtain ⟨f, hf, hjoin⟩ := make_groups P.link_symm (P.link_ir hs) (P.link_degree hs)
  obtain ⟨Q, hq, hinj⟩ := P.repaint hs f hf
  refine ⟨Q, ?_⟩
  intro x y z hx hy hz hxy hyz
  obtain ⟨ix, _, h₂x⟩ := hq x hx
  obtain ⟨iy, h₀y, h₂y⟩ := hq y hy
  obtain ⟨iz, h₀z, _⟩ := hq z hz
  rw [h₂x,h₀y] at hxy
  rw [h₂y,h₀z] at hyz
  have hlink : P.link y x := ⟨iy, ix, Or.inr hxy.symm⟩
  obtain ⟨w, hw, he⟩ := hjoin y x hlink
  have heq : w = y := by
    rcases hw.2.2 with ha|ha
    · have hwz := P.toY_inj (Nat.zero_le s) (P.inside_mem.mp hw.2.1).1
        (P.inside_mem.mp iz).1 (ha.symm.trans hyz)
      exact hinj w y (hwz.symm ▸ hz) hy he
    · have hwx := P.toY_inj (show 2 ≤ s by omega) (P.inside_mem.mp hw.2.1).2
        (P.inside_mem.mp ix).2 (ha.symm.trans hxy.symm)
      exact hinj w y (hwx.symm ▸ hx) hy he
  exact P.link_ir hs (heq ▸ hw)

noncomputable abbrev U := P.missing 1
noncomputable abbrev D := P.missing 0

omit [Nonempty E] in
lemma sep : Disjoint P.U P.D := by
  intro S hU hD x hx
  have ha : P.hole x = 1 := P.missing_mem.mp (hU hx)
  have hb : P.hole x = 0 := P.missing_mem.mp (hD hx)
  omega

lemma sizes [DecidableEq E] [Fintype Y] [Nonempty Y] (hs : 4 ≤ s) :
    1 ≤ P.U.card ∧ P.D.card = P.U.card ∧ Fintype.card Y = s * P.U.card := by
  have hu : P.U.card + Fintype.card Y = Fintype.card X := P.missing_card (by omega)
  have hd : P.D.card + Fintype.card Y = Fintype.card X := P.missing_card (by omega)
  have he := B.card_left.symm.trans B.card_right
  rw [← hu] at he
  have hp : Fintype.card Y = s * P.U.card := by
    nlinarith
  have hy : 0 < Fintype.card Y := Fintype.card_pos
  refine ⟨?_, by omega, hp⟩
  by_contra! h
  rw [show P.U.card = 0 by omega, mul_zero] at hp
  omega

end Paint
end BAM.Close
