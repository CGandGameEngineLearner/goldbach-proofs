import Conjectures.TriangleLogSaving.Oy01.Projection
import Conjectures.TriangleLogSaving.Oy01.Base
namespace OYpos
open Finset PairErasure OWaux OY1.PosCheck
open scoped Classical

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma noPair {a i j : ℕ} (ha : a ∈ ({2,5} : Finset ℕ)) {w v : ℕ → ℝ}
    (hw : Pos w) (hv : Pos v) (h : same (M ∪ F.couple a) w v)
    (hi : i ∈ I) (hj : j ∈ I) (ij : i < j)
    (he : diff M w v = {row i,row j}) (hx : exactSet M (diff M w v)) : False := by
  have h1 : row i ∈ diff M w v := by rw [he]; simp
  have h2 : row j ∈ diff M w v := by rw [he]; simp
  rw [he] at hx
  obtain ⟨fi,fj,hc⟩ := (pairOK hi hj ij).mp hx
  have hp : (i,j) ∈ OV03.pairs := OV03.mem_p.mpr (OV01.mem2.mpr ⟨fi,fj,ij,hc⟩)
  obtain ⟨b,hb,bad,ne⟩ := test2 a ha (i,j) hp
  let d := fun x => w x - v x
  have nz : lin d i ≠ 0 := by
    change obs (row i) (fun x => w x - v x) ≠ 0
    rw [obs_minus,sub_ne_zero]
    exact (mem_filter.mp h1).2
  have red (g : ℕ → ℤ) (e : ∑ t ∈ I, (g t : ℝ) * lin d t = 0) :
      (g i : ℝ) * lin d i + g j * lin d j = 0 := by
    have ss : ({i,j} : Finset ℕ) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
    have off : ∀ t ∈ I, t ∉ ({i,j} : Finset ℕ) → (g t : ℝ) * lin d t = 0 := by
      intro t ht hn
      apply mul_eq_zero_of_right
      change obs (row t) (fun x => w x - v x) = 0
      rw [obs_minus,sub_eq_zero]
      by_contra no
      have u : row t ∈ diff M w v := mem_filter.mpr ⟨mem_image_of_mem row ht,no⟩
      rw [he] at u
      simp only [mem_insert,mem_singleton] at hn u
      exact hn (u.imp (PairErasure.inj ht hi) (PairErasure.inj ht hj))
    rw [← sum_subset ss off,sum_pair ij.ne] at e
    exact e
  have f := red (z 171) (relation d (show 171 ∈ checks by decide))
  have g := red (p a b) (fixed hw hv h hb h1 h2 h2 bad)
  have z0 : ((z 171 i : ℝ) * p a b j - z 171 j * p a b i) * lin d i = 0 := by
    linear_combination (p a b j : ℝ) * f - (z 171 j : ℝ) * g
  apply ne
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp z0).resolve_right nz)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma noTriple {a i j k : ℕ} (ha : a ∈ ({2,5} : Finset ℕ)) {w v : ℕ → ℝ}
    (hw : Pos w) (hv : Pos v) (h : same (M ∪ F.couple a) w v)
    (ht : (i,j,k) ∈ OV03.triples)
    (he : diff M w v = {row i,row j,row k}) : False := by
  obtain ⟨hi,hj,hk,ij,jk,_⟩ := OV01.mem3.mp (OV03.mem_t.mp ht)
  have r := test3 (i,j,k) ht a ha
  have h1 : row i ∈ diff M w v := by rw [he]; simp
  have h2 : row j ∈ diff M w v := by rw [he]; simp
  have h3 : row k ∈ diff M w v := by rw [he]; simp
  let d := fun x => w x - v x
  have nz : lin d i ≠ 0 := by
    change obs (row i) (fun x => w x - v x) ≠ 0
    rw [obs_minus,sub_ne_zero]
    exact (mem_filter.mp h1).2
  have red (u : ℕ → ℤ) (eu : ∑ t ∈ I, (u t : ℝ) * lin d t = 0) :
      (u i : ℝ) * lin d i + u j * lin d j + u k * lin d k = 0 := by
    have ss : ({i,j,k} : Finset ℕ) ⊆ I := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
    have off : ∀ t ∈ I, t ∉ ({i,j,k} : Finset ℕ) → (u t : ℝ) * lin d t = 0 := by
      intro l hl hn
      apply mul_eq_zero_of_right
      change obs (row l) (fun x => w x - v x) = 0
      rw [obs_minus,sub_eq_zero]
      by_contra no
      have u0 : row l ∈ diff M w v := mem_filter.mpr ⟨mem_image_of_mem row hl,no⟩
      rw [he] at u0
      exact hn ((memV hi hj hk hl).mp u0)
    rw [← sum_subset ss off,sum_insert (by simp [ij.ne,(ij.trans jk).ne]),
      sum_insert (by simp [jk.ne]),sum_singleton,← add_assoc] at eu
    exact eu
  have relations : ∀ c ∈ checks,
      (z c i : ℝ) * lin d i + z c j * lin d j + z c k * lin d k = 0 :=
    fun c hc => red _ (relation d hc)
  rcases r with ⟨b,hb,bad,ne⟩|⟨bad,bad',ne⟩
  · exact ne (minorZero nz _ _ _ (combine relations weightA) (combine relations weightB)
      (red (p a b) (fixed hw hv h hb h1 h2 h3 bad)))
  · exact ne (minorZero nz _ _ _ (relations 171 (by decide))
      (red (p a 0) (fixed (b := 0) hw hv h (by decide) h1 h2 h3 bad))
      (red (p a 1) (fixed (b := 1) hw hv h (by decide) h1 h2 h3 bad')))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma positive {a : ℕ} (ha : a ∈ ({2,5} : Finset ℕ)) {w v : ℕ → ℝ}
    (hw : Pos w) (hv : Pos v) (h : same (M ∪ F.couple a) w v) : eqD w v := by
  by_contra ne
  have old : same M w v := fun C hc => h _ (mem_union_left _ hc)
  have sub : diff M w v ⊆ M := filter_subset _ _
  have ex : exactSet M (diff M w v) := ⟨w,v,hw,hv,ne,old,rfl⟩
  have ch : ∀ C, C ∈ diff M w v ↔ C ∈ M ∧ obs C w ≠ obs C v := fun _ => mem_filter
  rcases OV01.bound hw hv ne old ch with h2|h3
  · obtain ⟨i,hi,j,hj,ij,e⟩ := OV01.split2 sub h2
    exact noPair ha hw hv h hi hj ij e ex
  · obtain ⟨i,hi,j,hj,k,hk,ij,jk,e⟩ := OV01.split3 sub h3
    have hx : OV01.Exact (OV01.three (i,j,k)) := by
      refine ⟨w,v,hw,hv,ne,old,?_⟩
      change ∀ C, C ∈ ({row i,row j,row k} : Cuts) ↔ _
      rw [← e]
      exact ch
    exact noTriple ha hw hv h (OV03.mem_t.mpr (OV01.only3 hi hj hk ij jk hx)) e
end OYpos

namespace OY1
open F Finset
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma activeInj {k : ℕ} (hk : k = 2 ∨ k = 5) : inj pos (PairErasure.M ∪ couple k) := by
  intro w v hw hv h
  exact OYpos.positive (a := k) (w := w) (v := v)
    (by simpa only [mem_insert,mem_singleton] using hk) hw hv h
end OY1
