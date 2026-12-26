import Conjectures.TriangleLogSaving.Ox02.Vectors
namespace OX2
open Finset F F.Probe
open scoped Classical
noncomputable section

private def remainder (d : ℕ → ℝ) (a b c e : ℝ) (x : ℕ) :=
  d x - a * dir vecA x - b * dir vecB x - c * dir vecC x - e * dir vecD x

private lemma subtract (U : Finset ℕ) (d : ℕ → ℝ) (a b c e : ℝ) :
    lin U (remainder d a b c e) =
    lin U d - a * lin U (dir vecA) - b * lin U (dir vecB) -
    c * lin U (dir vecC) - e * lin U (dir vecD) := by
  unfold lin remainder
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> ring

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private lemma reduceDry {H : Finset (Finset ℕ)} (hh : H ∈ best)
    (d : ℕ → ℝ) (a b c e : ℝ)
    (old : ∀ U ∈ B, lin U (remainder d a b c e) = 0)
    (dry : ∀ U ∈ H, U ∉ act H → lin U d = 0)
    (either : a = 0 ∨ c = 0 ∨ b * 2821680 - a * 15676 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have van {U : Finset ℕ} (hu : U ∈ H) (hn : U ∉ act H) :
      lin U (remainder d a b c e) = 0 := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hu,_,old,h⟩)
  obtain ⟨_,⟨U,hu,hn,i,hi,hx,h0⟩,V,hv,hm,j,hj,hy,h1⟩ := dry_rows hh
  have one := van hu hn
  have two := van hv hm
  obtain ⟨ud,uo,_⟩ := dryEval hi hx
  obtain ⟨ua,ub,uc⟩ := uo h0
  obtain ⟨vd,_,vo⟩ := dryEval hj hy
  obtain ⟨va,vc⟩ := vo h1
  rw [subtract,dry U hu hn,ua,uc,ud] at one
  have bz : b = 0 := (mul_eq_zero.mp (show b * lin U (dir vecB) = 0 by
    linarith only [one])).resolve_right ub
  rw [subtract,dry V hv hm,vd,bz] at two
  have az : a = 0 := by
    rcases either with he|he|he
    · exact he
    · rw [he] at two
      exact (mul_eq_zero.mp (show a * lin V (dir vecA) = 0 by
        linarith only [two])).resolve_right va
    · linarith only [he,bz]
  rw [az] at two
  have cz := (mul_eq_zero.mp (show c * lin V (dir vecC) = 0 by
    linarith only [two])).resolve_right vc
  exact ⟨az,bz,cz⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma eliminate {H : Finset (Finset ℕ)} (hh : H ∈ best)
    (d : ℕ → ℝ)
    (old : ∀ i ∈ I \ L, i ≠ 2 → i ≠ 11 → i ≠ 146 → i ≠ 127 → lin (r i) d = 0)
    (dry : ∀ U ∈ H, U ∉ act H → lin U d = 0)
    (either : lin (r 11) d = 0 ∨ lin (r 146) d = 0) :
    lin (r 2) d = 0 ∧ lin (r 11) d = 0 ∧ lin (r 146) d = 0 := by
  let a := lin (r 2) d / 15676
  let b := (lin (r 11) d + lin (r 2) d) / 2821680
  let c := lin (r 146) d / 7838
  let e := lin (r 127) d / 141084
  have van : ∀ U ∈ B, lin U (remainder d a b c e) = 0 := by
    intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨ha,hb,hc,he⟩ := oldEval hi
    rw [subtract,ha,hb,hc,he]
    by_cases i2 : i = 2
    · subst i
      norm_num [a]
      all_goals ring
    by_cases i11 : i = 11
    · subst i
      norm_num [a,b]
      all_goals ring
    by_cases i146 : i = 146
    · subst i
      norm_num [c]
      all_goals ring
    by_cases i127 : i = 127
    · subst i
      norm_num [e]
      all_goals ring
    simp only [old i hi i2 i11 i146 i127,if_neg i2,if_neg i11,if_neg i146,if_neg i127,
      mul_zero,sub_zero]
  have cas : a = 0 ∨ c = 0 ∨ b * 2821680 - a * 15676 = 0 := by
    rcases either with h|h
    · right; right
      unfold a b
      rw [h]
      ring
    · right; left
      unfold c; rw [h,zero_div]
  obtain ⟨az,bz,cz⟩ := reduceDry hh d a b c e van dry cas
  unfold a at az
  unfold b at bz
  unfold c at cz
  exact ⟨by linarith only [az],by linarith only [az,bz],by linarith only [cz]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma restrict {H T S : Finset (Finset ℕ)} (hh : H ∈ best) (ht : T ∈ quads (B ∪ H))
    (hs : S ⊆ T) (he : exactSet (B ∪ H) S) : S ⊆ insert (r 127) (act H) := by
  have th : ten H := (mem_filter.mp (mem_filter.mp hh).1).2.1
  have absent {U : Finset ℕ} (hu : U ∈ H) : U ∉ B := (mem_filter.mp (th.1 hu)).2.1.2.1
  have base (i : ℕ) (hi : i ∈ I \ L) : r i ∈ B := mem_image_of_mem _ hi
  have na {U : Finset ℕ} (hu : U ∈ B) : U ∉ act H :=
    fun h => absent (mem_filter.mp h).1 hu
  obtain ⟨w,v,_,_,_,_,hd⟩ := he
  let d := fun x => w x - v x
  have eq (U : Finset ℕ) : lin U d = lin U w - lin U v := by
    unfold lin d
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    split <;> ring
  have diffU {U : Finset ℕ} (hu : U ∈ B ∪ H) : U ∈ S ↔ lin U d ≠ 0 := by
    rw [← hd,OX2.diff,mem_filter,and_iff_right hu,eq,sub_ne_zero]
  have ht_original := ht
  rw [classified hh] at ht
  simp only [mem_insert,mem_singleton] at ht
  have cover {U : Finset ℕ} (hu : U ∈ S) :
      U ∈ act H ∨ U = r 2 ∨ U = r 11 ∨ U = r 146 ∨ U = r 127 := by
    have h := hs hu
    rcases ht with hT|hT|hT|hT <;> rw [hT] at h <;>
      simp only [mem_union,mem_insert,mem_singleton] at h
    · exact h.imp_right (Or.imp_right Or.inl)
    · exact h.imp_right (Or.imp_right (fun v => Or.inr (Or.inl v)))
    · exact h.imp_right (fun z => Or.elim z (fun v => Or.inr (Or.inr (Or.inr v))) (fun v => Or.inr (Or.inl v)))
    · exact h.imp_right (fun z => Or.elim z (fun v => Or.inr (Or.inr (Or.inr v))) (fun v => Or.inr (Or.inr (Or.inl v))))
  have dry : ∀ U ∈ H, U ∉ act H → lin U d = 0 := by
    intro U hu hn
    by_contra nz
    have z := (cover ((diffU (mem_union_right B hu)).mpr nz)).resolve_left hn
    rcases z with h|h|h|h <;> rw [h] at hu <;> exact absent hu (base _ (by decide))
  have old : ∀ i ∈ I \ L, i ≠ 2 → i ≠ 11 → i ≠ 146 → i ≠ 127 → lin (r i) d = 0 := by
    intro i hi n2 n11 n146 n127
    by_contra nz
    have h := base i hi
    have z := (cover ((diffU (mem_union_left H h)).mpr nz)).resolve_left (na h)
    rcases z with u|u|u|u
    · exact n2 (Petal.inj_r (mem_sdiff.mp hi).1 (by decide) u)
    · exact n11 (Petal.inj_r (mem_sdiff.mp hi).1 (by decide) u)
    · exact n146 (Petal.inj_r (mem_sdiff.mp hi).1 (by decide) u)
    · exact n127 (Petal.inj_r (mem_sdiff.mp hi).1 (by decide) u)
  have either : lin (r 11) d = 0 ∨ lin (r 146) d = 0 := by
    by_contra! fail
    have h11 := hs ((diffU (mem_union_left H (base 11 (by decide)))).mpr fail.1)
    have h146 := hs ((diffU (mem_union_left H (base 146 (by decide)))).mpr fail.2)
    have hn (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) : r i ≠ r j :=
      fun h => ne (Petal.inj_r hi hj h)
    have not11 := na (base 11 (by decide))
    have not146 := na (base 146 (by decide))
    rcases ht with t|t|t|t <;> rw [t] at h11 h146 <;>
      simp only [mem_union,mem_insert,mem_singleton,not11,not146,false_or] at h11 h146
    · rcases h146 with u|u <;> exact hn _ _ (by decide) (by decide) (by decide) u
    · rcases h11 with u|u <;> exact hn _ _ (by decide) (by decide) (by decide) u
    · rcases h146 with u|u <;> exact hn _ _ (by decide) (by decide) (by decide) u
    · rcases h11 with u|u <;> exact hn _ _ (by decide) (by decide) (by decide) u
  obtain ⟨z2,z11,z146⟩ := eliminate hh d old dry either
  intro U hu
  have hm : U ∈ B ∪ H := (mem_powersetCard.mp (mem_filter.mp ht_original).1).1 (hs hu)
  have nz := (diffU hm).mp hu
  rcases cover hu with u|u|u|u|u
  · exact mem_insert_of_mem u
  · exact (nz (u.symm ▸ z2)).elim
  · exact (nz (u.symm ▸ z11)).elim
  · exact (nz (u.symm ▸ z146)).elim
  · exact mem_insert.mpr (.inl u)
end
end OX2
