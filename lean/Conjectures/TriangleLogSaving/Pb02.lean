import Mathlib
import Conjectures.TriangleLogSaving.Ow05

/- This proof adapts the encoding, rank arguments, cover and change of
   representation of Conjectures.TriangleLogSaving.Ow05 (Choose, Clash,
   Finish, JoinNine, Light and Cast). Only four frames may be tested here.
   The key new case is noFive: saturation of the nine passive classes
   and the cost bound force incompatible representatives of tag 408. -/

namespace F.Cup.PB
open Finset
open scoped Classical

def probes : Finset (Finset (Finset ℕ)) :=
  {{r 59,r 128,r 152},{r 93,r 126,r 136},{r 97,r 118,r 139},{r 133,r 140,r 165}}

def pass := fun H : Finset (Finset ℕ) => H ⊆ E ∧ free (B ∪ H) ∧ sep (B ∪ H) ∧
  ∀ T ∈ probes, ∀ C ∈ (B ∪ H) \ T, fullRank (((B ∪ H) \ T).erase C)

def cert (H : Finset (Finset ℕ)) := ∀ k < 4, ∀ C ∈ (B ∪ H) \ (focus k).image r,
  fullRank (((B ∪ H) \ (focus k).image r).erase C)

def relax (H : Finset (Finset ℕ)) := (∀ C ∈ H, small C ∧ ok C) ∧
  free (B ∪ H) ∧ sep (B ∪ H) ∧ cert H

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem probes_iff (T : Finset (Finset ℕ)) : T ∈ probes ↔ ∃ k < 4, T = (focus k).image r := by
  have h0 : (focus 0).image r = ({r 59,r 128,r 152} : Finset (Finset ℕ)) := by
    change ({59,128,152} : Finset ℕ).image r = _
    rw [image_insert,image_insert,image_singleton]
  have h1 : (focus 1).image r = ({r 93,r 126,r 136} : Finset (Finset ℕ)) := by
    change ({93,126,136} : Finset ℕ).image r = _
    rw [image_insert,image_insert,image_singleton]
  have h2 : (focus 2).image r = ({r 97,r 118,r 139} : Finset (Finset ℕ)) := by
    change ({97,118,139} : Finset ℕ).image r = _
    rw [image_insert,image_insert,image_singleton]
  have h3 : (focus 3).image r = ({r 133,r 140,r 165} : Finset (Finset ℕ)) := by
    change ({133,140,165} : Finset ℕ).image r = _
    rw [image_insert,image_insert,image_singleton]
  simp only [probes,mem_insert,mem_singleton]
  constructor
  · rintro (e|e|e|e)
    · exact ⟨0,by decide,e.trans h0.symm⟩
    · exact ⟨1,by decide,e.trans h1.symm⟩
    · exact ⟨2,by decide,e.trans h2.symm⟩
    · exact ⟨3,by decide,e.trans h3.symm⟩
  · rintro ⟨k,hk,rfl⟩
    interval_cases k
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h3))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem relax_of {H : Finset (Finset ℕ)} (h : pass H) : relax H :=
  ⟨fun C hc => ⟨(mem_filter.mp (h.1 hc)).2.1,(mem_filter.mp (h.1 hc)).2.2.1⟩,
    h.2.1,h.2.2.1, fun k hk => h.2.2.2 _ ((probes_iff _).mpr ⟨k,hk,rfl⟩)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem focus_base {k j : ℕ} (hk : k < 4) (hj : j ∈ focus k) : j ∈ I \ L := by
  have aux : ∀ k ∈ range 4, ∀ j ∈ focus k, j ∈ I \ L := by decide +kernel
  exact aux k (mem_range.mpr hk) j hj

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem upper : ∃ H, pass H ∧ H.card = 15 := by
  obtain ⟨H,h,sz⟩ := F.achieved F.Run.survives
  have hs : H ⊆ E := by
    intro C hc
    obtain ⟨sm,ho⟩ := h.1 C hc
    refine mem_filter.mpr ⟨mem_powerset.mpr sm.1,sm,ho,?_⟩
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro S ht
    apply eq_empty_iff_forall_notMem.mp h.2.1 S
    obtain ⟨hS,w⟩ := mem_filter.mp ht
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hS
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (insert_subset (mem_union_right B hc) subset_union_left),sz⟩,w⟩
  refine ⟨H,⟨hs,h.2.1,h.2.2.1,?_⟩,sz⟩
  intro T ht C hC d hd
  obtain ⟨k,hk,rfl⟩ := (probes_iff T).mp ht
  apply safe_bound h.2.2.2 (Or.inl hk) (mem_sdiff.mp hC).1
  · intro i hi hn ne
    apply hd _
    refine mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_union_left _ (mem_image_of_mem _ hi),?_⟩⟩
    intro hh
    obtain ⟨j,hj,he⟩ := mem_image.mp hh
    have eq := Separation.Petal.inj_r (mem_sdiff.mp (focus_base hk hj)).1 (mem_sdiff.mp hi).1 he
    exact hn (eq ▸ hj)
  intro U hu ne
  apply hd _
  refine mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_union_right _ hu,?_⟩⟩
  intro z
  apply (h.1 U hu).1.2.1
  obtain ⟨i,hi,rfl⟩ := mem_image.mp z
  exact mem_image_of_mem _ (focus_base hk hi)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pbBound {H : Finset (Finset ℕ)} (s : cert H) {k : ℕ} (hk : k < 4)
    {C : Finset ℕ} (_he : C ∈ B ∪ H) {d : ℕ → ℝ}
    (hb : ∀ i ∈ I \ L, i ∉ focus k → r i ≠ C → lin (r i) d = 0)
    (hh : ∀ U ∈ H, U ≠ C → lin U d = 0) : ∀ x ∈ D, d x = 0 := by
  let A := (B ∪ H) \ (focus k).image r
  have h0 : 0 ∈ I \ L := by decide +kernel
  have hA : r 0 ∈ A := by
    refine mem_sdiff.mpr ⟨mem_union_left _ (mem_image_of_mem _ h0),?_⟩
    intro z
    obtain ⟨j,hj,he⟩ := mem_image.mp z
    have eq := Separation.Petal.inj_r (mem_sdiff.mp (focus_base hk hj)).1 (mem_sdiff.mp h0).1 he
    have hn : 0 ∉ focus k := by interval_cases k <;> decide +kernel
    exact hn (eq ▸ hj)
  have ex : ∃ e ∈ A, A.erase e ⊆ A.erase C := by
    by_cases h : C ∈ A
    · exact ⟨C,h,Subset.rfl⟩
    rw [erase_eq_of_notMem h]
    exact ⟨r 0,hA,erase_subset _ _⟩
  obtain ⟨e,em,sub⟩ := ex
  apply s k hk e em d
  intro U hU
  obtain ⟨ne,hb'⟩ := mem_erase.mp (sub hU)
  obtain ⟨hm,hf⟩ := mem_sdiff.mp hb'
  rcases mem_union.mp hm with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hb i hi (fun hi' => hf (mem_image_of_mem _ hi')) ne
  exact hh U h ne

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem encodePB {H : Finset (Finset ℕ)} (h : relax H) : ∃ a, Encodes H a := by
  have hs : H ⊆ E := by
    intro C hc
    obtain ⟨sm,ho⟩ := h.1 C hc
    refine mem_filter.mpr ⟨mem_powerset.mpr sm.1,sm,ho,?_⟩
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro S ht
    apply eq_empty_iff_forall_notMem.mp h.2.1 S
    obtain ⟨hS,w⟩ := mem_filter.mp ht
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hS
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (insert_subset (mem_union_right B hc) subset_union_left),sz⟩,w⟩
  choose! a ha using fun C (hc : C ∈ H) => listed C (hs hc)
  refine ⟨a,?_,ha⟩
  intro C hc U hu eq
  exact axis_unique (hs hc) (hs hu) (ha _ hc) (eq.symm ▸ ha _ hu)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem prepPB {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ} (h : relax H)
    (ha : Encodes H a) : ready (H.image a) := by
  refine ⟨fun i hi => (inside ha hi).1, ?_⟩
  intro t ht
  have hg : probe t ∈ gaps :=
    (Separation.Petal.listed (mem_range.mpr (boundedXi t (List.mem_range.mpr ht)))).1
  obtain ⟨C,hC,hc⟩ := gap_hit h.2.2.1 hg
  exact ⟨a C,mem_image_of_mem _ hC,to_mt (ha.2 _ hC) (mem_filter.mp hg).1 hc⟩

section
open F.Cup.Collision
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pbBlock {H : Finset (Finset ℕ)} {z : Finset ℕ → ℕ} (h : relax H) (hz : Encodes H z)
    {a b i j p n : ℕ} (hi : i ∈ H.image z) (hj : j ∈ H.image z)
    (hw : witness a b i j p n = true) : False := by
  classical
  obtain ⟨ha,hb,hne,hd,m,hm,hj0,ha0,hb0,hi0⟩ := balanced hw
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hj
  have hx0 := (flip_at (hz.2 X hx) m).mpr hi0
  have hy0 := (flip_at (hz.2 Y hy) m).mpr hj0
  have hxy : X ≠ Y := fun eq => hd (congrArg z eq)
  have haB : r a ∈ B := mem_image_of_mem r ha
  have hbB : r b ∈ B := mem_image_of_mem r hb
  have hab : r a ≠ r b := by
    intro eq
    have hne' := Separation.Petal.inj_r (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 eq
    exact hne (congrArg code hne')
  have hX : X ∉ B := (h.1 X hx).1.2.1
  have hY : Y ∉ B := (h.1 Y hy).1.2.1
  have out (V : Finset ℕ) (hv : V ∈ B) : V ∉ ({X,Y} : Finset (Finset ℕ)) := by
    intro e
    rcases mem_insert.mp e with rfl|e
    · exact hX hv
    · rw [mem_singleton] at e
      exact hY (e ▸ hv)
  have ha' : r a ∉ ({r b,X,Y} : Finset (Finset ℕ)) :=
    fun e => out _ haB ((mem_insert.mp e).resolve_left hab)
  let F : Finset (Finset ℕ) := {r a,r b,X,Y}
  have hf : F ∈ (B ∪ H).powersetCard 4 := by
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro C hc
      simp only [F,mem_insert,mem_singleton] at hc
      rcases hc with rfl|rfl|rfl|rfl
      · exact mem_union_left _ haB
      · exact mem_union_left _ hbB
      · exact mem_union_right _ hx
      · exact mem_union_right _ hy
    · unfold F
      rw [card_insert_of_notMem ha',card_insert_of_notMem (out _ hbB),card_pair hxy]
  apply (eq_empty_iff_forall_notMem.mp h.2.1) F
  refine mem_filter.mpr ⟨hf,m,hm,?_⟩
  intro C hc
  simp only [F,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl
  · exact ha0
  · exact hb0
  · exact hx0
  · exact hy0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pbNoLink {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
    (h : relax H) (ha : Encodes H a)
    {i j : ℕ} (hi : i ∈ H.image a) (hj : j ∈ H.image a) : link i j = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  simp only [link,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
  obtain ⟨⟨⟨⟨hu,hv⟩,eu⟩,ev⟩,hn⟩ := he
  have q := List.all_eq_true.mp (List.all_eq_true.mp approved (index i)
    (List.mem_range.mpr hu)) (index j) (List.mem_range.mpr hv)
  have cert : certify (index i) (index j) = true := by simpa only [hn,Bool.not_true,Bool.false_or] using q
  unfold certify at cert
  exact pbBlock h ha (eu.symm ▸ hi : orig (index i) ∈ H.image a)
    (ev.symm ▸ hj : orig (index j) ∈ H.image a) cert

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pbClear {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
    (h : relax H) (ha : Encodes H a) :
    ∀ i ∈ H.image a, ∀ j ∈ H.image a, clash i j = false := by
  intro i hi j hj
  unfold clash
  split
  · exact pbNoLink h ha hi hj
  · exact pbNoLink h ha hj hi
end

section
variable {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
variable (ht : Tested) (ha : Encodes H a) (hs : cert H)
include ht ha hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pbTake {k e : ℕ} (hk : k < 4) (he : e ∈ H.image a)
    {A : Finset ℕ} (hA : ∀ i ∈ H.image a, i ≠ e → tag i ≠ 0 ∨ tr k i → i ∈ A) :
    spansOn (frame k) A := by
  obtain ⟨M,hM,rfl⟩ := mem_image.mp he
  intro w hw
  have hwk : within (frame k) := fun _ hj => frame_lt hj
  apply unique hwk
  apply pbBound hs hk (mem_union_right B hM)
  · intro i hi hn _
    rw [show r i = paint (code i) from rfl,action hwk]
    exact zero_at w (fun j hj => frame_avoid hj hi hn)
  intro C hc hn
  have ix := ha.2 C hc
  rw [flip_at ix,action hwk]
  by_cases h : tag (a C) ≠ 0 ∨ tr k (a C)
  · exact hw _ (hA _ (mem_image_of_mem _ hc) (fun e => hn (ha.1 hc hM e)) h)
  push Not at h
  exact zero_at w (quiet ix.1 ht h.1 (by omega) (by simpa using h.2))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pbSix {k : ℕ} (hk : k < 4) (rdy : ready (H.image a)) :
    6 ≤ (nz (H.image a)).card + (hits (H.image a) k).card := by
  let S := H.image a
  let A := nz S ∪ hits S k
  have req (e : ℕ) (he : e ∈ S) : 5 ≤ (A.erase e).card := by
    rw [← dim_data.1 k (good_tri (Or.inl hk))]
    apply by_rank
    apply pbTake ht ha hs hk he
    intro i hi ne h
    refine mem_erase.mpr ⟨ne,?_⟩
    rcases h with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  obtain ⟨b,hb,_⟩ := rdy.2 0 (by decide)
  have base := (req b hb).trans (card_le_card (erase_subset b A))
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < A.card by omega)
  have hsub : A ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have low := req e (hsub he)
  rw [card_erase_of_mem he] at low
  have up : A.card ≤ (nz S).card + (hits S k).card := card_union_le _ _
  change 6 ≤ (nz S).card + (hits S k).card
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pbNo {k l : ℕ} (hk : k < 4) (z : hits (H.image a) k = ∅)
    (hl : 4 ≤ l) (hl' : l < 16) (y : hits (H.image a) l = ∅) :
    spansOn (region k l) (nz (H.image a)) := by
  have r := dim_data.2.1 k (List.mem_range.mpr hk)
  have ll := good_er hl hl'
  have bound := inner (r.2 l ll).2
  have key := dim_data.2.2.1 l ll
  have mem : F.r (er l) ∈ B := mem_image_of_mem _ key.2.2
  intro w hw
  apply unique bound
  apply pbBound hs hk (mem_union_left _ mem)
  · intro i hi hn he
    rw [show F.r i = paint (code i) from rfl,action bound]
    apply zero_at
    intro j hj
    rcases mem_insert.mp hj with e|h
    · have eq : place j = er l := (congrArg place e).trans key.2.1
      apply table.2.1 i hi j (good_axis (bound j hj))
      exact fun h => he (congrArg F.r (h.trans eq))
    exact frame_avoid h hi hn
  intro C hc _
  have ix := ha.2 C hc
  rw [flip_at ix,action bound]
  have hx := mem_image_of_mem a hc
  by_cases h : tag (a C) = 0
  · apply zero_at
    intro j hj
    have miss (q : ℕ) (htq : hits (H.image a) q = ∅) : tr q (a C) = false := by
      by_contra! hq
      exact eq_empty_iff_forall_notMem.mp htq _ (mem_filter.mpr ⟨hx,by simpa using hq⟩)
    rcases mem_insert.mp hj with e|g
    · subst j
      exact quiet ix.1 ht h (by omega : l < 21) (miss l y) _ key.1
    exact quiet ix.1 ht h (by omega : k < 21) (miss k z) _ g
  exact hw _ (mem_filter.mpr ⟨hx,h⟩)
end

section
open Nine
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem allOwners {S U : Finset ℕ} (r : ready S) (u : U ⊆ nz S)
    (h : ∀ i ∈ S, ∀ j ∈ S, clash i j = false)
    (uniq : ∀ i ∈ U, ∀ j ∈ U, tag i = tag j → tag i ≠ 1 → i = j)
    (few : ¬(43 ∈ U.image tag ∧ 441 ∈ U.image tag ∧ 443 ∈ U.image tag)) :
    range 9 ⊆ (S \ U).image owner := by
  obtain ⟨b,hb,avoid⟩ : ∃ b ∈ [43,441,443], b ∉ U.image tag := by
    by_contra! e
    exact few ⟨e 43 (by simp),e 441 (by simp),e 443 (by simp)⟩
  let P := fun p : ℕ => p < 35 ∧ ∃ i ∈ U, kind i = p ∧ color p = tag i ∧
    tag i ≠ 1 ∧ i ∈ entries p
  have miss (p : ℕ) (hp : P p) : color p ≠ b := by
    obtain ⟨_,i,hi,_,hc,_⟩ := hp
    intro e
    exact avoid (mem_image.mpr ⟨i,hi,hc.symm.trans e⟩)
  have fits (p : ℕ) (hp : P p) (q : ℕ) (hq : P q) : compat p q = true := by
    obtain ⟨lp,i,hi,ki,ci,ni,mi⟩ := hp
    obtain ⟨lq,j,hj,kj,cj,_,mj⟩ := hq
    by_cases e : color p = color q
    · have eq := uniq i hi j hj (ci.symm.trans (e.trans cj)) ni
      have pq : p = q := ki.symm.trans ((congrArg kind eq).trans kj)
      simp [compat,pq]
    · have clear := h i (mem_filter.mp (u hi)).1 j (mem_filter.mp (u hj)).1
      have nc : conflict p q = false := by
        cases dc : conflict p q with
        | false => rfl
        | true => rw [edge lp lq dc mi mj] at clear; contradiction
      simp [compat,e,nc]
  have cover : range 9 ⊆ (S \ U).image owner := by
    intro q hq
    have lq := mem_range.mp hq
    have hq' := List.mem_range.mpr lq
    by_contra no
    have take (t : ℕ) (ht : t ∈ tasks q) : ∃ p ∈ picks t, P p := by
      have w := List.all_eq_true.mp (List.all_eq_true.mp indices q hq') t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at w
      obtain ⟨i,hi,hm⟩ := r.2 t w.1
      obtain ⟨own,good⟩ := row (r.1 i hi) lq ht hm
      have ui : i ∈ U := by
        by_contra nu
        exact no (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,nu⟩,own⟩)
      obtain ⟨pk,cc,nn,mm⟩ := good.resolve_left (mem_filter.mp (u ui)).2
      have lim : kind i < 35 := of_decide_eq_true (List.all_eq_true.mp w.2 (kind i) pk)
      exact ⟨kind i,pk,lim,i,ui,rfl,cc,nn,mm⟩
    have e := open_of_cover miss fits (tasks q) [] (by simp) take
    have d := List.all_eq_true.mp (List.all_eq_true.mp F.Cup.Nine.blocked b hb) q hq'
    rw [e] at d
    contradiction
  exact cover

end

open F.Cup.WCost
open F.Cup.Nine (owner)
namespace Audit

def rules (i : ℕ) : Prop :=
  (tag i ≠ 0 ∨ (owner i < 9 ∧ 0 < spend i)) →
  (tr 3 i = true → tag i = 0 ∧ owner i = 0) ∧
  (mt 679 i = true → tag i = 0 ∧ (owner i = 0 ∨ owner i = 3) ∧ tr 3 i = false) ∧
  (mt 426 i = true → tag i = 0 ∧ (owner i = 0 ∨ owner i = 1) ∧ tr 3 i = false) ∧
  (mt 539 i = true → tag i = 0 ∧ (owner i = 1 ∨ owner i = 6) ∧ mt 426 i = false) ∧
  (mt 269 i = true → ((tag i = 0 ∧ owner i = 6) ∨ tag i = 408) ∧ mt 539 i = false) ∧
  (mt 730 i = true → ((tag i = 0 ∧ owner i = 3) ∨ tag i = 408) ∧
    mt 679 i = false ∧ mt 269 i = false)

instance (i : ℕ) : Decidable (rules i) := by unfold rules; infer_instance

def audit (i : ℕ) : Bool := decide (rules i)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch0 : (List.range 320).all (fun j => audit (0+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch320 : (List.range 320).all (fun j => audit (320+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch640 : (List.range 320).all (fun j => audit (640+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch960 : (List.range 320).all (fun j => audit (960+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch1280 : (List.range 320).all (fun j => audit (1280+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch1600 : (List.range 320).all (fun j => audit (1600+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch1920 : (List.range 320).all (fun j => audit (1920+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch2240 : (List.range 320).all (fun j => audit (2240+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch2560 : (List.range 320).all (fun j => audit (2560+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch2880 : (List.range 320).all (fun j => audit (2880+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch3200 : (List.range 320).all (fun j => audit (3200+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch3520 : (List.range 320).all (fun j => audit (3520+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch3840 : (List.range 320).all (fun j => audit (3840+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch4160 : (List.range 320).all (fun j => audit (4160+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch4480 : (List.range 297).all (fun j => audit (4480+j)) = true := by decide +kernel

theorem piece {a n i : ℕ} (h : (List.range n).all (fun j => audit (a+j)) = true)
    (lo : a ≤ i) (hi : i < a+n) : audit i = true := by
  simpa only [Nat.add_sub_of_le lo] using List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))

set_option maxHeartbeats 4000000 in
theorem auditOK (i : ℕ) (hi : i < 4777) : audit i = true := by
  by_cases h0 : i < 320
  · exact piece batch0 (by omega) h0
  by_cases h320 : i < 640
  · exact piece batch320 (by omega) h320
  by_cases h640 : i < 960
  · exact piece batch640 (by omega) h640
  by_cases h960 : i < 1280
  · exact piece batch960 (by omega) h960
  by_cases h1280 : i < 1600
  · exact piece batch1280 (by omega) h1280
  by_cases h1600 : i < 1920
  · exact piece batch1600 (by omega) h1600
  by_cases h1920 : i < 2240
  · exact piece batch1920 (by omega) h1920
  by_cases h2240 : i < 2560
  · exact piece batch2240 (by omega) h2240
  by_cases h2560 : i < 2880
  · exact piece batch2560 (by omega) h2560
  by_cases h2880 : i < 3200
  · exact piece batch2880 (by omega) h2880
  by_cases h3200 : i < 3520
  · exact piece batch3200 (by omega) h3200
  by_cases h3520 : i < 3840
  · exact piece batch3520 (by omega) h3520
  by_cases h3840 : i < 4160
  · exact piece batch3840 (by omega) h3840
  by_cases h4160 : i < 4480
  · exact piece batch4160 (by omega) h4160
  exact piece batch4480 (by omega) hi

end Audit

set_option maxHeartbeats 8000000 in
theorem noFive {S : Finset ℕ} (r : ready S)
    (h : ∀ i ∈ S, ∀ j ∈ S, clash i j = false)
    (n : (nz S).card = 5) (b : S.card ≤ 14)
    (h0 : 1 ≤ (hits S 0).card) (h1 : 1 ≤ (hits S 1).card)
    (h2 : 1 ≤ (hits S 2).card) (h3 : 1 ≤ (hits S 3).card)
    (o : one (nz S)) (f : few (nz S)) : False := by
  have cover := allOwners r (U := nz S) (Subset.refl _) h o f
  have size : (S \ nz S).card ≤ 9 := by
    have sub : nz S ⊆ S := filter_subset _ _
    rw [card_sdiff_of_subset sub]
    omega
  have exactCover : (S \ nz S).image owner = range 9 := by
    symm
    apply eq_of_subset_of_card_le cover
    rw [card_range]
    exact card_image_le.trans size
  have inj : Set.InjOn owner ↑(S \ nz S) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [exactCover,card_range]
    exact size
  have pm {i : ℕ} (hi : i ∈ S) (hz : tag i = 0) : i ∈ S \ nz S :=
    mem_sdiff.mpr ⟨hi, fun a => (mem_filter.mp a).2 hz⟩
  have uq {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (zi : tag i = 0) (zj : tag j = 0)
      (he : owner i = owner j) : i = j := inj (pm hi zi) (pm hj zj) he
  have low : 17 ≤ ∑ i ∈ S, spend i := by
    simp only [spend, sum_add_distrib, ← Finset.mul_sum, sum_point]
    have h725 := min_one r 725 (by decide)
    have h678 := min_one r 678 (by decide)
    have h783 := min_one r 783 (by decide)
    have h538 := min_one r 538 (by decide)
    have h697 := min_one r 697 (by decide)
    have h60 := min_one r 60 (by decide)
    unfold hits at h0 h1 h2 h3
    omega
  have sp (i : ℕ) (hi : i ∈ S) (hz : tag i = 0) : 0 < spend i := by
    have sub : (∑ j ∈ S.erase i, spend j) ≤ ∑ j ∈ S.erase i, 2 * quota j := by
      refine sum_le_sum ?_
      intro j hj
      have w := WCost.checked j (r.1 j (mem_erase.mp hj).2)
      simp only [WCost.check, Bool.and_eq_true, decide_eq_true_eq] at w
      exact w.1
    rw [← Finset.mul_sum] at sub
    have t := add_sum_erase S spend hi
    have u := add_sum_erase S quota hi
    rw [sum_quota S,show quota i = 1 by simp [quota,hz]] at u
    omega
  have ht (i : ℕ) (hi : i ∈ S) := (of_decide_eq_true (Audit.auditOK i (r.1 i hi)) :
    Audit.rules i) (by
      by_cases hz : tag i = 0
      · refine Or.inr ⟨mem_range.mp ?_,sp i hi hz⟩
        rw [← exactCover]
        exact mem_image_of_mem _ (pm hi hz)
      exact Or.inl hz)
  obtain ⟨i,hi⟩ := card_pos.mp h3
  obtain ⟨hI,mi⟩ := mem_filter.mp hi
  obtain ⟨zi,oi⟩ := (ht i hI).1 mi
  obtain ⟨a,ha,ma⟩ := r.2 679 (by decide)
  obtain ⟨za,oa,na⟩ := (ht a ha).2.1 ma
  have oa' : owner a = 3 := oa.resolve_left fun e => by
    rw [uq ha hI za zi (e.trans oi.symm),mi] at na
    contradiction
  obtain ⟨c,hc,mc⟩ := r.2 426 (by decide)
  obtain ⟨zc,oc,nc⟩ := (ht c hc).2.2.1 mc
  have oc' : owner c = 1 := oc.resolve_left fun e => by
    rw [uq hc hI zc zi (e.trans oi.symm),mi] at nc
    contradiction
  obtain ⟨d,hd,md⟩ := r.2 539 (by decide)
  obtain ⟨zd,od,nd⟩ := (ht d hd).2.2.2.1 md
  have od' : owner d = 6 := od.resolve_left fun e => by
    rw [uq hd hc zd zc (e.trans oc'.symm),mc] at nd
    contradiction
  obtain ⟨x,hx,mx⟩ := r.2 269 (by decide)
  obtain ⟨ox,nx⟩ := (ht x hx).2.2.2.2.1 mx
  have tx : tag x = 408 := ox.resolve_left fun e => by
    rw [uq hx hd e.1 zd (e.2.trans od'.symm),md] at nx
    contradiction
  obtain ⟨y,hy,my⟩ := r.2 730 (by decide)
  obtain ⟨oy,ny,ny'⟩ := (ht y hy).2.2.2.2.2 my
  have ty : tag y = 408 := oy.resolve_left fun e => by
    rw [uq hy ha e.1 za (e.2.trans oa'.symm),ma] at ny
    contradiction
  have eq := o x (mem_filter.mpr ⟨hx,by omega⟩) y (mem_filter.mpr ⟨hy,by omega⟩)
    (tx.trans ty.symm) (by omega)
  rw [← eq,mx] at ny'
  contradiction

set_option maxHeartbeats 2000000 in
theorem pbMain {S : Finset ℕ} (r : ready S)
    (h : ∀ i ∈ S, ∀ j ∈ S, clash i j = false)
    (ha : ∀ k < 4, 6 ≤ (nz S).card + (hits S k).card)
    (hb : (nz S).card = 5 → (hits S 3).card = 1 →
      one (nz S) ∧ few (nz S))
    (hc : ∀ k < 4, hits S k = ∅ → ∀ l, 4 ≤ l → l < 16 → hits S l = ∅ →
      ∃ U ⊆ nz S, 6 ≤ U.card ∧
        (∀ i ∈ U, ∀ j ∈ U, tag i = tag j → tag i ≠ 1 → i = j) ∧
        ¬(43 ∈ U.image tag ∧ 441 ∈ U.image tag ∧ 443 ∈ U.image tag)) :
    15 ≤ S.card := by
  by_contra! too_small
  have b : S.card ≤ 14 := by omega
  have w := weight r
  have h0 := ha 0 (by decide)
  have h1 := ha 1 (by decide)
  have h2 := ha 2 (by decide)
  have h3 := ha 3 (by decide)
  have low : 5 ≤ (nz S).card := by omega
  by_cases n : (nz S).card = 5
  · have single : (hits S 3).card = 1 := by omega
    obtain ⟨o,f⟩ := hb n single
    exact noFive r h n b (by omega) (by omega) (by omega) (by omega) o f
  · have spare : S.card - (nz S).card ≤ 8 := by omega
    obtain ⟨l,hl,hu,el⟩ := erase_some r spare
    have missing : ∃ k < 4, hits S k = ∅ := by
      by_contra! all_hit
      have a0 := card_pos.mpr (all_hit 0 (by decide))
      have a1 := card_pos.mpr (all_hit 1 (by decide))
      have a2 := card_pos.mpr (all_hit 2 (by decide))
      have a3 := card_pos.mpr (all_hit 3 (by decide))
      omega
    obtain ⟨k,hk,ek⟩ := missing
    obtain ⟨U,u,large,uniq,few⟩ := hc k hk ek l hl hu el
    have small := nine r u h uniq few
    have us : U ⊆ S := fun _ hi => (mem_filter.mp (u hi)).1
    rw [card_sdiff_of_subset us] at small
    omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pbCoded (ht : Tested) {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
    (h : relax H) (ha : Encodes H a) : 15 ≤ H.card := by
  have rdy := prepPB h ha
  have hs := h.2.2.2
  rw [← card_image_of_injOn ha.1]
  refine pbMain rdy (pbClear h ha) (fun k hk => pbSix ht ha hs hk rdy) ?_ ?_
  · intro n m
    obtain ⟨e,he⟩ := card_eq_one.mp m
    have mem : e ∈ hits (H.image a) 3 := by rw [he]; exact mem_singleton_self _
    have bound : spansOn (frame 3) (nz (H.image a)) := by
      refine pbTake ht ha hs (by decide : 3 < 4) (mem_filter.mp mem).1 ?_
      intro i hi hn hu
      refine mem_filter.mpr ⟨hi,hu.resolve_right ?_⟩
      intro x
      have g : i ∈ hits (H.image a) 3 := mem_filter.mpr ⟨hi,x⟩
      rw [he] at g
      exact hn (mem_singleton.mp g)
    obtain ⟨U,hU,hb,oneU,fewU⟩ := representative (dim_data.2.1 3 (by decide)).1 ht rdy bound
    rw [dim_data.1 3 (by decide)] at hb
    have heq : U = nz (H.image a) := eq_of_subset_of_card_le hU (by omega)
    rw [heq] at oneU fewU
    exact ⟨oneU,fewU⟩
  intro k hk z l hl hl' y
  obtain ⟨n,t⟩ := (dim_data.2.1 k (List.mem_range.mpr hk)).2 l (good_er hl hl')
  obtain ⟨U,hu,hb,ho,hf⟩ := representative t ht rdy (pbNo ht ha hs hk z hl hl' y)
  rw [n] at hb
  exact ⟨U,hu,hb,ho,hf⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem answer : (∃ H, pass H ∧ H.card = 15) ∧ ∀ H, pass H → 15 ≤ H.card := by
  refine ⟨upper,?_⟩
  intro H h
  have a := relax_of h
  obtain ⟨u,hu⟩ := encodePB a
  exact pbCoded reviewed a hu
end F.Cup.PB

open F F.Cup.PB Finset
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
theorem Conjectures.TriangleLogSaving.Pb02 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let L : Finset ℕ := {30,37,47,103,121,173}
let B := (I \ L).image r
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let laws := D.powerset.filter fun W => Even W.card ∧ ∀ U ∈ B, Even (U ∩ W).card
let ok := fun U : Finset ℕ => ∀ W ∈ laws, Even (U ∩ W).card
let small := fun C : Finset ℕ => C ⊆ D ∧ C ∉ B ∧ C.card ≤ 85
let quads := fun M : Finset (Finset ℕ) => (M.powersetCard 4).filter fun F =>
  ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ ∀ C ∈ F, lin C m = 0
let free := fun M : Finset (Finset ℕ) => quads M = ∅
let E := D.powerset.filter fun C => small C ∧ ok C ∧ free (insert C B)
let tests := (D ×ˢ D ×ˢ D ×ˢ D).filter fun t =>
  let (x,y,z,u) := t
  (x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)
let hit := fun (C : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) =>
  let (x,y,z,u) := t
  (x ∈ C ↔ y ∉ C) ∧ (if x = z then (x ∈ C ↔ u ∉ C) else (z ∈ C ↔ u ∈ C))
let count := fun (M : Finset (Finset ℕ)) (t : ℕ × ℕ × ℕ × ℕ) => (M.filter fun C => hit C t).card
let three := fun M => ∀ t ∈ tests, t.1 = t.2.2.1 → 2 ≤ count M t
let four := fun M => ∀ t ∈ tests, t.1 ≠ t.2.2.1 → 2 ≤ count M t
let sep := fun M => three M ∧ four M
let full := fun M : Finset (Finset ℕ) =>
  ∀ d : ℕ → ℝ, (∀ C ∈ M, lin C d = 0) → ∀ x ∈ D, d x = 0
let probes : Finset (Finset (Finset ℕ)) :=
  {{r 59,r 128,r 152},{r 93,r 126,r 136},{r 97,r 118,r 139},{r 133,r 140,r 165}}
let pass := fun H : Finset (Finset ℕ) => H ⊆ E ∧ free (B ∪ H) ∧ sep (B ∪ H) ∧
  ∀ F ∈ probes, ∀ C ∈ (B ∪ H) \ F, full (((B ∪ H) \ F).erase C)
(∃ H, pass H ∧ H.card = 15) ∧ ∀ H, pass H → 15 ≤ H.card) := by
  intro d ii raw rr le bb lin0 laws0 ok0 sm0 quad0 free0 e0 tests0 hit0 count0 tri0 four0 sep0
    full0 probes0 pass0
  have same_filter {α : Type} (s : Finset α) (q p : α → Prop) (dq : DecidablePred q)
      (dp : DecidablePred p) (he : ∀ a ∈ s, q a ↔ p a) :
      @Finset.filter α q dq s = @Finset.filter α p dp s := by
    ext x
    simp only [mem_filter]
    exact and_congr_right (he x)
  have dn : (fun a b : ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ℕ) := Subsingleton.elim _ _
  have df : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  have re : rr = r := by
    rw [← old_eq]
    funext i
    unfold rr old
    refine same_filter _ _ _ _ _ ?_
    intro x _
    rfl
  have ll : le = L := by
    unfold le L
    rw [dn]
  have be : bb = B := by
    simp only [bb,B,ll,re,ii,I]
    rw [dn,df]
  have lw : laws0 = laws := by
    unfold laws0 laws
    refine same_filter _ _ _ _ _ ?_
    intro F _
    rw [be,dn]
  have oe0 : ok0 = ok := by
    unfold ok0 ok
    rw [lw,dn]
  have el : lin0 = lin := by
    funext U w
    unfold lin0 lin
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx,ite_true,ite_false]
  have sm : sm0 = small := by
    unfold sm0 small
    rw [be]
    rfl
  have qu : quad0 = quads := by
    funext M
    unfold quad0 quads
    refine same_filter _ _ _ _ _ ?_
    intro G _
    rw [el]
    rfl
  have fr : free0 = free := by
    unfold free0 free
    rw [qu]
  have ts : tests0 = tests := by
    unfold tests0 tests
    refine same_filter _ _ _ _ _ ?_
    intro t _
    rw [dn]
  have hh : hit0 = hit := by
    funext V t
    obtain ⟨x,y,z,w⟩ := t
    by_cases he : x = z <;> simp only [hit0,hit,he,ite_true,ite_false]
  have cc : count0 = count := by
    funext V t
    unfold count0 count
    apply congrArg Finset.card
    refine same_filter _ _ _ _ _ ?_
    intro C _
    rw [hh]
  have th : tri0 = three := by
    unfold tri0 three
    rw [ts,cc]
  have fo : four0 = four := by
    unfold four0 four
    rw [ts,cc]
  have se : sep0 = sep := by
    unfold sep0 sep
    rw [th,fo]
  have de : (fun a b : Finset (Finset ℕ) => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Finset (Finset ℕ))) := Subsingleton.elim _ _
  have ee : e0 = E := by
    unfold e0 E
    refine same_filter _ _ _ _ _ ?_
    intro C _
    rw [sm,oe0,fr,be,df]
  have ful : full0 = fullRank := by
    unfold full0 fullRank
    rw [el]
    rfl
  have pp : probes0 = probes := by
    unfold probes0 probes
    rw [re,df,de]
  have pa : pass0 = F.Cup.PB.pass := by
    unfold pass0 F.Cup.PB.pass
    rw [ee,fr,se,pp,ful,be,df]
  rw [pa]
  exact answer
