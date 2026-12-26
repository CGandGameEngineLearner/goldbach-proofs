import Conjectures.TriangleLogSaving.Ox04.Lower
import Conjectures.TriangleLogSaving.Ox04.Expansion

namespace OX4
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
set_option maxHeartbeats 4000000 in
private lemma onRows {i : ℕ} (hi : i ∈ I \ L) {d : ℕ → ℝ}
    (hd : ∀ C ∈ B, C ≠ r i → lin C d = 0) :
    ∀ x ∈ I \ L, x ≠ i → lin (r x) d = 0 := by
  intro x hx ne
  exact hd (r x) (mem_image_of_mem r hx)
    (fun e => ne (Petal.inj_r (mem_sdiff.mp hx).1 (mem_sdiff.mp hi).1 e))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma need_iff {H : Cuts} {q : State} {i : ℕ} (hh : H ∈ family)
    (eq : H \ act H = dry q) (hq : q ∈ stocks) (hi : i ∈ I \ L) :
    r i ∈ need H ↔ ∀ j ∈ ids q, i ∉ denied j := by
  obtain ⟨ht,hf⟩ := (mem_filter.mp hh).2
  have hb : r i ∈ B := mem_image_of_mem r hi
  have out : r i ∉ H := by
    intro h
    exact (mem_filter.mp (ht.1 h)).2.1.2.1 hb
  rw [need,mem_filter,and_iff_right hb]
  constructor
  · intro hn j hj
    unfold fullRank at hn
    obtain ⟨d,h⟩ := not_forall.mp hn
    obtain ⟨hd,ne⟩ := not_imp.mp h
    have nz : lin (r i) d ≠ 0 := by
      intro h0
      apply ne
      apply hf d
      intro U hu
      by_cases he : U = r i
      · rw [he,h0]
      exact hd U (mem_erase.mpr ⟨he,hu⟩)
    have hz := onRows hi (d := d)
      (fun U hu he => hd U (mem_erase.mpr ⟨he,mem_union_left _ hu⟩))
    have tj : tile j ∈ H \ act H := by rw [eq]; exact mem_image_of_mem tile hj
    have inH := (mem_sdiff.mp tj).1
    apply (response hi (ids_sub hq hj) d hz nz).mp
    exact hd _ (mem_erase.mpr ⟨fun e => out (e ▸ inH),mem_union_right _ inH⟩)
  · intro allow rank
    have v : detects := by intro C i h; exact live_axis h
    have h2 := (upper_rows v H ht).1
    have sz : (B ∪ act H).card ≤ D.card := by
      have bu : B.card ≤ 169 := card_image_le.trans (by
        change (I \ L).card ≤ 169
        decide +kernel)
      exact (card_union_le B (act H)).trans ((Nat.add_le_add bu h2).trans (by decide))
    obtain ⟨d,hd⟩ := interp (full_active hf) sz (fun C => if C = r i then 1 else 0)
    have nz : lin (r i) d ≠ 0 := by rw [hd _ (mem_union_left _ hb),if_pos rfl]; norm_num
    have hz := onRows hi (d := d)
      (fun U hu he => (hd U (mem_union_left _ hu)).trans (if_neg he))
    have van : ∀ U ∈ (B ∪ H).erase (r i), lin U d = 0 := by
      intro U hu
      obtain ⟨ne,hs⟩ := mem_erase.mp hu
      by_cases ua : U ∈ B ∪ act H
      · exact (hd U ua).trans (if_neg ne)
      have absent := not_or.mp (mt mem_union.mpr ua)
      have dryU : U ∈ H \ act H :=
        mem_sdiff.mpr ⟨(mem_union.mp hs).resolve_left absent.1,absent.2⟩
      rw [eq] at dryU
      obtain ⟨j,hj,rfl⟩ := mem_image.mp dryU
      exact (response hi (ids_sub hq hj) d hz nz).mpr (allow j hj)
    have zero := rank d van
    apply nz
    unfold lin
    apply sum_eq_zero
    intro x hx
    simp [zero x hx]
end OX4
