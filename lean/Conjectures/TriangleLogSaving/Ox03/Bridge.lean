import Conjectures.TriangleLogSaving.Ox03.Config

namespace OX3
open F Finset
open scoped Classical

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma interp {J : Finset (Finset ℕ)} (hJ : fullRank J) (hs : J.card ≤ D.card)
    (v : Finset ℕ → ℝ) : ∃ w : ℕ → ℝ, ∀ U ∈ J, lin U w = v U := by
  let liftD (f : ↥D → ℝ) (x : ℕ) := if h : x ∈ D then f ⟨x,h⟩ else 0
  let L : (↥D → ℝ) →ₗ[ℝ] (↥J → ℝ) := {
    toFun := fun f i => lin i.val (liftD f)
    map_add' := by
      intro a b
      ext i
      simp only [lin,Pi.add_apply,← sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [liftD,dite_eq_left hx,Pi.add_apply]
      split <;> ring
    map_smul' := by
      intro c a
      ext i
      simp only [lin,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [liftD,dite_eq_left hx,Pi.smul_apply,smul_eq_mul]
      split <;> ring }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro f hf
    have hw := hJ (liftD f) (fun i hi => congrFun (LinearMap.mem_ker.mp hf) ⟨i,hi⟩)
    change f = 0
    ext x
    simpa only [liftD,dite_eq_left x.property,Pi.zero_apply] using hw x.val x.property
  have dim : Module.finrank ℝ (↥D → ℝ) = Module.finrank ℝ (↥J → ℝ) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    simpa only [Module.finrank_pi,Fintype.card_coe] using hs
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi
    (fun i : ↥J => v i.val)
  exact ⟨liftD f,fun i hi => congrFun hf ⟨i,hi⟩⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma subLin (C : Finset ℕ) (w v : ℕ → ℝ) :
    lin C (fun x => w x - v x) = lin C w - lin C v := by
  unfold lin
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x _
  split <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma addLin (C : Finset ℕ) (w v : ℕ → ℝ) :
    lin C (fun x => w x + v x) = lin C w + lin C v := by
  unfold lin
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  split <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma direction {M T : Cuts} (h : T ∈ modes M 4) :
    T ∈ quads M ∧ ∃ d : ℕ → ℝ, ∀ U ∈ M, (U ∈ T ↔ lin U d ≠ 0) := by
  obtain ⟨ht,w,v,hw,hv,_,same0,hd⟩ := mem_filter.mp h
  constructor
  · refine mem_filter.mpr ⟨ht,fun x => w x + v x,fun x hx => add_pos (hw x hx) (hv x hx),?_⟩
    intro U hu
    rw [← hd] at hu
    obtain ⟨hm,hn⟩ := mem_filter.mp hu
    rw [addLin,(sq_eq_sq_iff_eq_or_eq_neg.mp (same0 U hm)).resolve_left hn,neg_add_cancel]
  · refine ⟨fun x => w x - v x,?_⟩
    intro U hu
    rw [← hd,diff,@mem_filter,and_iff_right hu,subLin,sub_ne_zero]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private lemma create {M S : Cuts} (ht : S ∈ quads M) {d : ℕ → ℝ}
    (hd : ∀ U ∈ M, lin U d ≠ 0 ↔ U ∈ S) : S ∈ modes M 4 := by
  obtain ⟨hc,m,hp,hf0⟩ := mem_filter.mp ht
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hc
  have hn : S.Nonempty := card_pos.mp (by rw [sz]; decide)
  refine mem_filter.mpr ⟨hc,?_⟩
  let a := ∑ x ∈ D, |d x| / m x
  let z (x : ℕ) := (a + 1) * m x
  have hz : ∀ x ∈ D, |d x| < z x := by
    intro x hx
    have hh : |d x| / m x ≤ a := single_le_sum (f := fun y => |d y| / m y)
      (fun y hy => div_nonneg (abs_nonneg _) (hp y hy).le) hx
    have hl : |d x| / m x < a + 1 := hh.trans_lt (lt_add_one a)
    exact (div_lt_iff₀ (hp x hx)).mp hl
  have hobs (U : Finset ℕ) (hu : U ∈ S) : lin U z = 0 := by
    refine Eq.trans (b := (a + 1) * lin U m) ?_ (by rw [hf0 U hu,mul_zero])
    unfold lin
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp [hx,z]
  have ne (U : Finset ℕ) (hu : U ∈ S) :
      lin U (fun x => z x + d x) ≠ lin U (fun x => z x - d x) := by
    rw [addLin,subLin]
    intro e
    exact (hd U (sub hu)).mpr hu (by linarith)
  refine ⟨fun x => z x + d x,fun x => z x - d x,?_,?_,?_,?_,?_⟩
  · intro x hx
    linarith [(abs_lt.mp (hz x hx)).1]
  · intro x hx
    exact sub_pos.mpr (abs_lt.mp (hz x hx)).2
  · intro he
    obtain ⟨U,hu⟩ := hn
    apply ne U hu
    unfold lin
    apply sum_congr rfl
    intro x hx
    have ex := he x hx
    change z x + d x = z x - d x at ex
    simp only [ex]
  · intro U hu
    rw [addLin,subLin]
    by_cases h : U ∈ S
    · simp [hobs U h]
    · have h0 := not_ne_iff.mp (mt (hd U hu).mp h)
      simp [h0]
  · ext U
    rw [diff,mem_filter]
    refine ⟨fun ⟨hu,hU⟩ => (hd U hu).mp ?_,fun h => ⟨sub h,ne U h⟩⟩
    intro h0
    apply hU
    simp only [addLin,subLin,h0,add_zero,sub_zero]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma realize {k q i j} (hk : k ∈ stages) (hq : q ∈ stocks)
    (hi : i ∈ I \ L) (hj : j ∈ I \ L) (_ij : i ≠ j)
    (ht : block k i j ∈ quads (board k q))
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (dryZero : ∀ d : ℕ → ℝ, (∀ x ∈ I \ L,
      lin (r x) d = if x = i then a else if x = j then b else 0) →
      ∀ U ∈ dry q, lin U d = 0) : block k i j ∈ modes (board k q) 4 := by
  have lt := stage_lt hk
  have full0 := (Probe.rank_sample k (mem_range.mpr lt)).mpr ((stage_ok k (mem_range.mpr lt)).mp hk)
  have sz : (B ∪ couple k).card ≤ D.card := by
    have bu : B.card ≤ 169 := card_image_le.trans (by
      change (I \ L).card ≤ 169
      decide +kernel)
    have bd := card_union_le B (couple k)
    rw [(sample_checked k (List.mem_range.mpr lt)).2.1] at bd
    exact bd.trans ((Nat.add_le_add_right bu 2).trans (by decide))
  have nc {U : Finset ℕ} (hu : U ∈ B) : U ∉ couple k := by
    intro hh
    exact (mem_filter.mp (sample_sub lt (couple_sub k hh))).2.1.2.1 hu
  let y (U : Finset ℕ) : ℝ := if U = r i then a else if U = r j then b else
    if U ∈ couple k then 1 else 0
  obtain ⟨d,hd⟩ := interp full0 sz y
  have base (x : ℕ) (hx : x ∈ I \ L) :
      lin (r x) d = if x = i then a else if x = j then b else 0 := by
    have h : r x ∈ B := mem_image_of_mem r hx
    have ex (u : ℕ) (hu : u ∈ I \ L) : r x = r u ↔ x = u :=
      ⟨Petal.inj_r (mem_sdiff.mp hx).1 (mem_sdiff.mp hu).1,congrArg r⟩
    rw [hd _ (mem_union_left _ h)]
    simp only [y,ex i hi,ex j hj,if_neg (nc h)]
  have small {U : Finset ℕ} (hu : U ∈ B ∪ couple k) :
      lin U d ≠ 0 ↔ U ∈ block k i j := by
    rw [hd _ hu,block,mem_union,mem_insert,mem_singleton]
    by_cases h : U = r i
    · simp [y,h,ha]
    by_cases g : U = r j
    · rw [show y U = b by simp only [y,if_neg h,if_pos g]]
      exact iff_of_true hb (Or.inr (Or.inr g))
    by_cases c : U ∈ couple k <;> simp [y,h,g,c]
  have sub : block k i j ⊆ B ∪ couple k :=
    union_subset subset_union_right
      (insert_subset (mem_union_left _ (mem_image_of_mem r hi))
        (singleton_subset_iff.mpr (mem_union_left _ (mem_image_of_mem r hj))))
  apply create ht (d := d)
  intro U hu
  refine ⟨fun hn => ?_,fun h => (small (sub h)).mpr h⟩
  refine (small (U := U) ?_).mp hn
  rcases mem_union.mp hu with hx | hx
  · exact mem_union_left _ hx
  exact mem_union_right _ ((mem_union.mp hx).resolve_right (fun hz => hn (dryZero d base U hz)))

end OX3
