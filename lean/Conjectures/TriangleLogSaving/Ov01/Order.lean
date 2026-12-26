import Conjectures.TriangleLogSaving.Ov01.Rules

namespace OV01
open PairErasure Finset

def two (p : ℕ × ℕ) : Finset (Finset ℕ) := {row p.1, row p.2}

def three (t : ℕ × ℕ × ℕ) : Finset (Finset ℕ) :=
  {row t.1, row t.2.1, row t.2.2}

private lemma ahead_iff {i j : ℕ} :
    j ∈ ahead i ↔ j ∈ I ∧ i < j ∧ edge i j = true := by
  simp only [ahead,I,mem_range,List.mem_filter,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq]

private lemma pair_iff {i j : ℕ} :
    (i,j) ∈ pairs ↔ i ∈ I ∧ j ∈ I ∧ i < j ∧ edge i j = true := by
  constructor
  · intro h
    obtain ⟨a,ha,t⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp t
    change (a,b) = (i,j) at eq
    cases eq
    exact ⟨mem_range.mpr (List.mem_range.mp ha),ahead_iff.mp hb⟩
  · rintro ⟨hi,tail⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (mem_range.mp hi),
      List.mem_map.mpr ⟨j,ahead_iff.mpr tail,rfl⟩⟩

lemma mem2 {i j : ℕ} :
    (i,j) ∈ doublets ↔ i ∈ fam ∧ j ∈ fam ∧ i < j ∧ edge i j = true := by
  change (i,j) ∈ pairs.filter _ ↔ _
  rw [List.mem_filter,pair_iff,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hi,hj,t⟩,a,b⟩
    exact ⟨mem_filter.mpr ⟨hi,a⟩,mem_filter.mpr ⟨hj,b⟩,t⟩
  · rintro ⟨hi,hj,t⟩
    obtain ⟨u,a⟩ := mem_filter.mp hi
    obtain ⟨v,b⟩ := mem_filter.mp hj
    exact ⟨⟨u,v,t⟩,a,b⟩

lemma mem3 {i j k : ℕ} :
    (i,j,k) ∈ triplets ↔ i ∈ I ∧ j ∈ I ∧ k ∈ I ∧ i < j ∧ j < k ∧
      edge i j = true ∧ edge i k = true ∧ edge j k = true ∧ pass i j k = true := by
  rw [triplets,List.mem_filter]
  constructor
  · rintro ⟨mem,p⟩
    obtain ⟨⟨a,b⟩,ab,t⟩ := List.mem_flatMap.mp mem
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp t
    change (a,b,c) = (i,j,k) at eq
    cases eq
    obtain ⟨ha,hb,lt,e⟩ := pair_iff.mp ab
    obtain ⟨m,f⟩ := List.mem_filter.mp hc
    obtain ⟨h,l,g⟩ := ahead_iff.mp m
    exact ⟨ha,hb,h,lt,l,e,f,g,p⟩
  · rintro ⟨hi,hj,hk,ij,jk,e,f,g,p⟩
    exact ⟨List.mem_flatMap.mpr ⟨(i,j),pair_iff.mpr ⟨hi,hj,ij,e⟩,
      List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨ahead_iff.mpr ⟨hk,jk,g⟩,f⟩,rfl⟩⟩,p⟩

private lemma row_eq {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) : row i = row j ↔ i = j :=
  ⟨inj hi hj,congrArg row⟩

private lemma in_two {i j x : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hx : x ∈ I) :
    row x ∈ two (i,j) ↔ x = i ∨ x = j := by
  change row x ∈ ({row i,row j} : Finset (Finset ℕ)) ↔ _
  rw [mem_insert,mem_singleton,row_eq hx hi,row_eq hx hj]

private lemma in_three {i j k x : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hx : x ∈ I) : row x ∈ three (i,j,k) ↔ x = i ∨ x = j ∨ x = k := by
  change row x ∈ ({row i,row j,row k} : Finset (Finset ℕ)) ↔ _
  rw [mem_insert,mem_insert,mem_singleton,row_eq hx hi,row_eq hx hj,row_eq hx hk]

set_option maxRecDepth 8192 in
theorem faithful2 : Set.InjOn two (↑doublets.toFinset : Set (ℕ × ℕ)) := by
  rintro ⟨i,j⟩ u ⟨a,b⟩ v eq
  obtain ⟨hi,hj,ij,_⟩ := mem2.mp (List.mem_toFinset.mp u)
  obtain ⟨ha,hb,ab,_⟩ := mem2.mp (List.mem_toFinset.mp v)
  have same (x : ℕ) (hx : x ∈ fam) : (x=i ∨ x=j) ↔ (x=a ∨ x=b) := by
    rw [← in_two (fam_sub hi) (fam_sub hj) (fam_sub hx),eq]
    exact in_two (fam_sub ha) (fam_sub hb) (fam_sub hx)
  have i' := (same i hi).mp (Or.inl rfl)
  have a' := (same a ha).mpr (Or.inl rfl)
  have j' := (same j hj).mp (Or.inr rfl)
  exact Prod.ext (by omega) (by omega)

set_option maxRecDepth 8192 in
theorem faithful3 : Set.InjOn three (↑triplets.toFinset : Set (ℕ × ℕ × ℕ)) := by
  rintro ⟨i,j,k⟩ u ⟨a,b,c⟩ v eq
  obtain ⟨hi,hj,hk,ij,jk,_⟩ := mem3.mp (List.mem_toFinset.mp u)
  obtain ⟨ha,hb,hc,ab,bc,_⟩ := mem3.mp (List.mem_toFinset.mp v)
  have same (x : ℕ) (hx : x ∈ I) : (x=i ∨ x=j ∨ x=k) ↔ (x=a ∨ x=b ∨ x=c) := by
    rw [← in_three hi hj hk hx,eq]
    exact in_three ha hb hc hx
  have ia : i = a := by
    have i' := (same i hi).mp (Or.inl rfl)
    have a' := (same a ha).mpr (Or.inl rfl)
    omega
  have kc : k = c := by
    have k' := (same k hk).mp (Or.inr (Or.inr rfl))
    have c' := (same c hc).mpr (Or.inr (Or.inr rfl))
    omega
  have jb : j = b := by
    have j' := (same j hj).mp (Or.inr (Or.inl rfl))
    omega
  exact Prod.ext ia (Prod.ext jb kc)

end OV01
