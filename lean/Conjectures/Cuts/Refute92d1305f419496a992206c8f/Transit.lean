import Conjectures.Cuts.Refute92d1305f419496a992206c8f.TransitBase
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Sieve

-- Uses the GR05 least-factor estimate adapted in Sieve.
open Finset Real
open scoped Classical
namespace AsymG

variable {n D : ℕ} {C : Finset ℕ}

private lemma stepInfo (s : Step n D) {p : ℕ} (hp : p ∈ keep n D C) :
    n < 2*p ∧ 4*(p+D) ≤ 3*n ∧ Crown.clean n (p+D) ∧
    ¬bad n p ∧ n-(p+D) ≡ n-p [MOD 2*modN n] := by
  have h := mem_filter.mp (mem_filter.mp hp).1
  have h' := h.1
  simp only [J, lo, hiB, mem_Icc] at h'
  have h1 : 4*(p+D) ≤ 3*n := by omega
  refine ⟨by omega, h1, h.2.2, (mem_filter.mp hp).2.1, Nat.modEq_iff_dvd.mpr ?_⟩
  rw [show (↑(n-p):ℤ) - ↑(n-(p+D)) = D by omega]
  exact_mod_cast s.dvd

private lemma hist (s : Step n D) (i : ℕ) :
    ((nextC n D C).filter fun x => x % (2*modN n)=i).card =
    (C.filter fun x => x % (2*modN n)=i).card := by
  let X := flip n (keep n D C)
  let Y := flip n ((keep n D C).image (· + D))
  let F := fun x => x % (2*modN n)=i
  have he : (X.filter F).card = (Y.filter F).card := by
    apply card_bij (fun x _ => x-D)
    · intro x hx
      obtain ⟨hx,hi⟩ := mem_filter.mp hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      rw [Nat.sub_sub]
      refine mem_filter.mpr ⟨mem_image.mpr ⟨p+D,mem_image.mpr ⟨p,hp,rfl⟩,rfl⟩,?_⟩
      exact Eq.trans (stepInfo s hp).2.2.2.2 hi
    · intro x hx y hy h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
      have := (stepInfo s hp).2.1
      have := (stepInfo s hq).2.1
      omega
    · intro x hx
      obtain ⟨hx,hi⟩ := mem_filter.mp hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact ⟨n-p,mem_filter.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,
        Eq.trans (stepInfo s hp).2.2.2.2.symm hi⟩,Nat.sub_sub _ _ _⟩
  have dis : Disjoint (C \ X) Y := (direct (n:=n) (D:=D) C).2.symm.mono_left sdiff_subset
  have eq : C \ X ∪ X = C := sdiff_union_of_subset (direct C).1
  calc
    _ = ((C \ X).filter F).card + (Y.filter F).card := by
      unfold nextC
      rw [filter_union]
      exact card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))
    _ = ((C \ X ∪ X).filter F).card := by
      rw [← he, filter_union, card_union_of_disjoint]
      exact (show Disjoint (C \ X) X from disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2).mono (filter_subset _ _) (filter_subset _ _)
    _ = _ := by rw [eq]

private lemma preserved (s : Step n D) {a x : ℕ} (ha : a ∈ A n)
    (h : x ≡ a [MOD modN n]) : x ∈ nextC n D C ↔ x ∈ C := by
  have hx : x ∉ flip n (keep n D C) := by
    intro hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (stepInfo s hp).2.2.2.1 ⟨a,ha,h⟩
  have hy : x ∉ flip n ((keep n D C).image (· + D)) := by
    intro hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hb,he⟩ := (stepInfo s hp).2.2.2
    exact hb ⟨a,ha,((he.of_dvd (dvd_mul_left _ _)).symm.trans h)⟩
  simp [nextC, hx, hy]

theorem transit {n D : ℕ} (g : Room n) (s : Step n D) {C : Finset ℕ} (ha : admissible n C) :
    admissible n (nextC n D C) ∧ (A n ∩ nextC n D C) = (A n ∩ C) := by
  have hn := g.n0
  have ok (x : ℕ) (hx : x ∈ nextC n D C) :
      x ∈ (Icc 1 n).filter (fun x => n ≤ 4*x ∧ 2*x < n) ∧
        sqrt (log n) < log (n-x).minFac := by
    rcases mem_union.mp hx with h|h
    · exact ⟨ha.1.1 (mem_sdiff.mp h).1,ha.1.2 _ (mem_sdiff.mp h).1⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hl,hu,hc,_⟩ := stepInfo s hp
    rw [show n-(n-(p+D))=p+D by omega]
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega⟩,clean_weak (by omega) (by omega) hc⟩
  refine ⟨⟨⟨fun x hx => (ok x hx).1,fun x hx => (ok x hx).2⟩,
    fun i hi => (ha.2.1 i hi).trans (hist s i).symm, ?_, ?_⟩,?_⟩
  · intro j hj
    rw [ha.2.2.1 j hj]
    have eq : ((A n ×ˢ C).filter fun p => (p.2:ℤ)-p.1=j*modN n) =
        ((A n ×ˢ nextC n D C).filter fun p => (p.2:ℤ)-p.1=j*modN n) := by
      ext ⟨a,x⟩
      simp only [mem_filter,mem_product]
      by_cases h : (x:ℤ)-a=j*modN n
      · by_cases ha' : a ∈ A n
        · have hm : a ≡ x [MOD modN n] := Nat.modEq_iff_dvd.mpr (h.symm ▸ dvd_mul_left _ _)
          rw [preserved s ha' hm.symm]
        simp [ha']
      simp [h]
    unfold cross
    rw [eq]
  · intro x hx
    rw [preserved s hx (show x+modN n ≡ x [MOD modN n] by simp [Nat.ModEq])]
    refine ⟨(ha.2.2.2 x hx).1, ((ha.2.2.2 x hx).2).trans ?_⟩
    by_cases h : modN n ≤ x
    · apply (preserved s hx _).symm
      rw [← Nat.sub_add_cancel h] -- replace the larger endpoint
      simp [Nat.ModEq]
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    have zc : 0 ∉ C := fun hc => by have := (mem_Icc.mp (mem_filter.mp (ha.1.1 hc)).1).1; omega
    have zy : 0 ∉ nextC n D C := fun hc => by have := (mem_Icc.mp (mem_filter.mp (ok 0 hc).1).1).1; omega
    simp [zc, zy]
  · ext x
    simp only [mem_inter]
    by_cases hx : x ∈ A n
    · rw [preserved s hx (Nat.ModEq.refl x)]
    simp [hx]

end AsymG
