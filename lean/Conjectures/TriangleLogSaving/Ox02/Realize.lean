import Conjectures.TriangleLogSaving.Ox02.Base

namespace OX2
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
private lemma directionX {H S : Finset (Finset ℕ)}
    (hf : fullRank (B ∪ H)) (h2 : (act H).card = 2)
    (hr : ∃ d : ℕ → ℝ, (∀ C ∈ B, C ≠ r 127 → lin C d = 0) ∧ lin (r 127) d ≠ 0 ∧
      ∀ C ∈ H, C ∉ act H → lin C d = 0) (hs : S ⊆ insert (r 127) (act H)) :
    ∃ w : ℕ → ℝ, ∀ U ∈ B ∪ H, lin U w ≠ 0 ↔ U ∈ S := by
  obtain ⟨d,hd,ne,off⟩ := hr
  have sz : (B ∪ act H).card ≤ D.card := by
    have bu : B.card ≤ 169 := card_image_le.trans (by
      change (I \ L).card ≤ 169
      decide +kernel)
    have bound := card_union_le B (act H)
    rw [h2] at bound
    exact bound.trans ((Nat.add_le_add_right bu 2).trans (by decide))
  obtain ⟨w,hw⟩ := interp (full_active hf) sz
    (fun U => if U ∈ S then lin (r 127) d else 0)
  let g : ℕ → ℝ := if r 127 ∈ S then d else fun _ => 0
  have eq : ∀ U ∈ B, lin U (fun x => w x - g x) = 0 := by
    intro U hu
    rw [subLin,hw U (mem_union_left _ hu),sub_eq_zero]
    by_cases he : U = r 127
    · subst U
      by_cases h : r 127 ∈ S <;> simp [g,h,lin]
    have hn : U ∉ S := by
      intro h
      obtain ⟨_,v,hv,hn⟩ := mem_filter.mp ((mem_insert.mp (hs h)).resolve_left he)
      exact hn (hv U hu)
    rw [if_neg hn]
    by_cases h : r 127 ∈ S
    · rw [show g = d from if_pos h,hd U hu he]
    · simp [g,h,lin]
  refine ⟨w,?_⟩
  intro U hu
  by_cases ha : U ∈ B ∪ act H
  · rw [hw U ha]
    by_cases h : U ∈ S <;> simp [h,ne]
  have no := not_or.mp (mt mem_union.mpr ha)
  have hU := (mem_union.mp hu).resolve_left no.1
  have hn : U ∉ S := by
    intro h
    have he := (mem_insert.mp (hs h)).resolve_right no.2
    exact no.1 (he.symm ▸ (show r 127 ∈ B from mem_image_of_mem r (by decide : 127 ∈ I \ L)))
  have hz : lin U (fun x => w x - g x) = 0 := by
    by_contra h
    exact no.2 (mem_filter.mpr ⟨hU,_,eq,h⟩)
  have zero : lin U g = 0 := by
    by_cases h : r 127 ∈ S
    · rw [show g = d from if_pos h,off U hU no.2]
    · simp [g,h,lin]
  rw [subLin,zero,sub_zero] at hz
  simp [hz,hn]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma realize {H S : Finset (Finset ℕ)} (_ht : ten H) (hf : fullRank (B ∪ H))
    (h2 : (act H).card = 2)
    (hr : ∃ d : ℕ → ℝ, (∀ C ∈ B, C ≠ r 127 → lin C d = 0) ∧ lin (r 127) d ≠ 0 ∧
      ∀ C ∈ H, C ∉ act H → lin C d = 0)
    (hm : ∃ m : ℕ → ℝ, pos m ∧ ∀ U ∈ S, lin U m = 0) (hn : S.Nonempty)
    (hs : S ⊆ insert (r 127) (act H)) : exactSet (B ∪ H) S := by
  have sub : S ⊆ B ∪ H := by
    intro U hu
    rcases mem_insert.mp (hs hu) with rfl|ha
    · exact mem_union_left _ (mem_image_of_mem r (by decide : 127 ∈ I \ L))
    · exact mem_union_right _ (mem_filter.mp ha).1
  obtain ⟨m,hp,hf0⟩ := hm
  obtain ⟨d,hd⟩ := directionX hf h2 hr hs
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
end OX2
