import Conjectures.TriangleLogSaving.Oa03.Witness

open Finset WOa01
namespace WOa03

lemma mem_I_mod : 94 ∈ I ∧ 95 ∈ I ∧ 138 ∈ I ∧ 140 ∈ I ∧ 175 ∈ I ∧ 176 ∈ I := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
lemma bridge (uniq : ∀ z ∈ pool, ∀ w v, collide z w v → ∀ S : Finset ℕ,
    (∀ i, i ∈ S ↔ i ∈ I ∧ dif z w v i ≠ 0) → z = y0 ∧ S = {86,177}) (old : ℕ → Finset ℕ) (hold : ∀ i ∈ I, old i = r0 i)
    (A' B' : Finset ℕ) (hA : A' = A) (hB : B' = B) :
    open scoped Classical in
    letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
    let enc := fun U : Finset ℕ => Even (U ∩ A').card ∧ Even (U ∩ B').card
    let split := fun (i j a : ℕ) =>
      let H := old i ∪ old j
      H.powerset.filter fun U => a ∈ U ∧ 2 ≤ U.card ∧ U.card ≤ 7 ∧
        2 ≤ (H \ U).card ∧ (H \ U).card ≤ 7 ∧ enc U ∧ enc (H \ U)
    let space := split 94 95 19 ×ˢ (split 138 140 24 ×ˢ split 175 176 7)
    let tab' := fun (z : Finset ℕ × Finset ℕ × Finset ℕ) (i : ℕ) =>
      if i = 94 then z.1 else if i = 95 then (old 94 ∪ old 95) \ z.1 else
      if i = 138 then z.2.1 else if i = 140 then (old 138 ∪ old 140) \ z.2.1 else
      if i = 175 then z.2.2 else if i = 176 then (old 175 ∪ old 176) \ z.2.2 else old i
    let lin' := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
    let sep' := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
    let tri := fun z => ∀ x ∈ D, ∀ y ∈ D, ∀ u ∈ D, x ≠ y → x ≠ u → y ≠ u →
      2 ≤ (I.filter fun i => sep' (tab' z i) x y ∧ sep' (tab' z i) x u).card
    let quad := fun z => ∀ x ∈ D, ∀ y ∈ D, ∀ u ∈ D, ∀ v ∈ D,
      x ≠ y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → u ≠ v →
      2 ≤ (I.filter fun i => sep' (tab' z i) x y ∧ ¬ sep' (tab' z i) u v).card
    let rankOK := fun z => ∀ e ∈ I, ∀ w : ℕ → ℝ,
      (∀ i ∈ I.erase e, lin' (tab' z i) w = 0) → ∀ x ∈ D, w x = 0
    let tested := space.filter fun z => tri z ∧ quad z ∧ rankOK z
    let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
    let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
    let y : Finset ℕ × Finset ℕ × Finset ℕ :=
      ({19,21,110,112},{24,52,93,126},{7,128,169})
    let collision := fun z w v => pos w ∧ pos v ∧ ¬ eqD w v ∧
      ∀ i ∈ I, (lin' (tab' z i) w)^2 = (lin' (tab' z i) v)^2
    y ∈ tested ∧ (∃ w v, collision y w v) ∧ ∀ z ∈ tested, ∀ w v, collision z w v →
      z = y ∧ (I.filter fun i => lin' (tab' z i) w ≠ lin' (tab' z i) v) = {86,177} := by
  subst hA; subst hB
  classical
  intro enc split space tab' lin' sep' tri quad rankOK tested pos eqD y collision
  have hH1 : old 94 ∪ old 95 = H1 := by rw [hold 94 mem_I_mod.1, hold 95 mem_I_mod.2.1, H_eqs.1]
  have hH2 : old 138 ∪ old 140 = H2 := by rw [hold 138 mem_I_mod.2.2.1, hold 140 mem_I_mod.2.2.2.1, H_eqs.2.1]
  have hH3 : old 175 ∪ old 176 = H3 := by rw [hold 175 mem_I_mod.2.2.2.2.1, hold 176 mem_I_mod.2.2.2.2.2, H_eqs.2.2]
  have hdecEq : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  have hsplit_eq (i j a : ℕ) (H : Finset ℕ) (hH : old i ∪ old j = H) :
      split i j a = splitB H a := by
    subst hH
    simp only [split, splitB, enc, encB, ← Nat.even_iff]
    congr!
  have hsp : space = S1F ×ˢ (S2F ×ˢ S3F) := by
    simp only [space, hsplit_eq 94 95 19 H1 hH1, hsplit_eq 138 140 24 H2 hH2,
      hsplit_eq 175 176 7 H3 hH3, split1_eq, split2_eq, split3_eq]
  have htab (z : Finset ℕ × Finset ℕ × Finset ℕ) (i : ℕ) (hi : i ∈ I) :
      tab' z i = tab z i := by
    simp only [tab', tab, ← hH1, ← hH2, ← hH3, ← hold i hi]
    congr!
  have htri_eq (z : Finset ℕ × Finset ℕ × Finset ℕ) : tri z ↔ triProp z := by
    unfold tri triProp
    refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun y => forall_congr' fun _ =>
      forall_congr' fun u => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => ?_
    have hf : @Finset.filter ℕ (fun i => sep' (tab' z i) x y ∧ sep' (tab' z i) x u)
          (fun _ => Classical.propDecidable _) I =
        I.filter fun i => sep (tab z i) x y ∧ sep (tab z i) x u := by
      ext i; simp only [mem_filter]
      exact and_congr_right fun hi => by rw [htab z i hi]
    exact Iff.of_eq (congrArg (2 ≤ Finset.card ·) hf)
  have hquad_eq (z : Finset ℕ × Finset ℕ × Finset ℕ) : quad z ↔ quadProp z := by
    unfold quad quadProp
    refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun y => forall_congr' fun _ =>
      forall_congr' fun u => forall_congr' fun _ => forall_congr' fun v => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => ?_
    have hf : @Finset.filter ℕ (fun i => sep' (tab' z i) x y ∧ ¬ sep' (tab' z i) u v)
          (fun _ => Classical.propDecidable _) I =
        I.filter fun i => sep (tab z i) x y ∧ ¬ sep (tab z i) u v := by
      ext i; simp only [mem_filter]
      exact and_congr_right fun hi => by rw [htab z i hi]
    exact Iff.of_eq (congrArg (2 ≤ Finset.card ·) hf)
  have hrank_eq (z : Finset ℕ × Finset ℕ × Finset ℕ) : rankOK z ↔ rankOKProp z := by
    unfold rankOK rankOKProp
    refine forall_congr' fun e => forall_congr' fun _ => forall_congr' fun w => ?_
    have her : @Finset.erase ℕ (fun _ _ => Classical.propDecidable _) I e = I.erase e := by
      rw [hdecEq]
    have hpre : (∀ i ∈ @Finset.erase ℕ (fun _ _ => Classical.propDecidable _) I e, lin' (tab' z i) w = 0) ↔
        (∀ i ∈ I.erase e, lin (tab z i) w = 0) := by
      rw [her]
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      rw [htab z i (mem_of_mem_erase hi)]
      have hlin : lin' (tab z i) w = lin (tab z i) w := by
        unfold lin' lin; refine sum_congr rfl fun x _ => by split_ifs <;> rfl
      rw [hlin]
    exact imp_congr hpre Iff.rfl
  have hfilt_tq : @Finset.filter _ (fun z => tri z ∧ quad z) (fun _ => Classical.propDecidable _) space =
      S1TQF ×ˢ (S2TQF ×ˢ S3TQF) := by
    ext z; simp only [mem_filter, hsp, mem_product, htri_eq, hquad_eq]
    constructor
    · rintro ⟨hz, ht, hq⟩
      have hti := (tri_iff (mem_product.mpr ⟨hz.1, mem_product.mpr hz.2⟩)).mp ht
      have hqi := (quad_iff (mem_product.mpr ⟨hz.1, mem_product.mpr hz.2⟩)).mp hq
      rw [← filter_eqs.2.2.2.2.2.1, ← filter_eqs.2.2.2.2.2.2.1, ← filter_eqs.2.2.2.2.2.2.2]
      exact ⟨mem_filter.mpr ⟨hz.1, hti.1, hqi.1⟩, mem_filter.mpr ⟨hz.2.1, hti.2.1⟩,
        mem_filter.mpr ⟨hz.2.2, hti.2.2, hqi.2⟩⟩
    · rintro ⟨h1, h2, h3⟩
      rw [← filter_eqs.2.2.2.2.2.1] at h1; rw [← filter_eqs.2.2.2.2.2.2.1] at h2; rw [← filter_eqs.2.2.2.2.2.2.2] at h3
      have hz : z ∈ S1F ×ˢ (S2F ×ˢ S3F) :=
        mem_product.mpr ⟨(mem_filter.mp h1).1, mem_product.mpr ⟨(mem_filter.mp h2).1, (mem_filter.mp h3).1⟩⟩
      exact ⟨⟨(mem_product.mp hz).1, mem_product.mp (mem_product.mp hz).2⟩,
        (tri_iff hz).mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2, (mem_filter.mp h3).2.1⟩,
        (quad_iff hz).mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h3).2.2⟩⟩
  have htested : tested = @Finset.filter _ (fun z => tri z ∧ quad z) (fun _ => Classical.propDecidable _) space := by
    ext z; simp only [tested, mem_filter]
    constructor
    · rintro ⟨hz, ht, hq, _⟩; exact ⟨hz, ht, hq⟩
    · rintro ⟨hz, ht, hq⟩
      have htq : z ∈ S1TQF ×ˢ (S2TQF ×ˢ S3TQF) := by
        rw [← hfilt_tq]
        exact (@mem_filter _ (fun z => tri z ∧ quad z) (fun _ => Classical.propDecidable _) space z).mpr ⟨hz, ht, hq⟩
      exact ⟨hz, ht, hq, (hrank_eq z).mpr (rankOK_of_tq htq)⟩
  have hy : y = y0 := by unfold y y0; congr!
  have hl (z : Z) (i : ℕ) (hi : i ∈ I) (w : W) : lin' (tab' z i) w = lin (tab z i) w := by
    rw [htab z i hi]; unfold lin' lin; refine sum_congr rfl fun x _ => by split_ifs <;> rfl
  have hc (z : Z) (w v : W) : collision z w v ↔ collide z w v := by
    unfold collision pos eqD collide
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [hl z i hi w,hl z i hi v]
  rw [htested,hfilt_tq,hy]
  refine ⟨ymem.1,?_,?_⟩
  · obtain ⟨w,v,h⟩ := exists_witness
    exact ⟨w,v,(hc y0 w v).mpr h⟩
  · intro z hz w v hv
    have hh := uniq z hz w v ((hc z w v).mp hv)
      (@Finset.filter ℕ (fun i => lin' (tab' z i) w ≠ lin' (tab' z i) v) (fun _ => Classical.propDecidable _) I)
      (fun i => by
        refine (@mem_filter ℕ (fun i => lin' (tab' z i) w ≠ lin' (tab' z i) v) (fun _ => Classical.propDecidable _) I i).trans ?_
        refine and_congr_right fun hi => ?_
        rw [hl z i hi w, hl z i hi v, dif, sub_ne_zero])
    exact ⟨hh.1,hh.2.trans (by congr!)⟩

end WOa03
