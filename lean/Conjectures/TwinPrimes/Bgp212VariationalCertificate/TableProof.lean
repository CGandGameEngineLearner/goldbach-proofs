import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Translated

section
namespace Bgp212.S4

def z : ℕ := 2^1632

private def slide (k : ℕ) : ℤ → ℤ
  | .ofNat a => .ofNat (a <<< (1632*k))
  | .negSucc a => -Int.ofNat ((a+1) <<< (1632*k))

private lemma slide_eq (k : ℕ) (v : ℤ) :
    slide k v = v * (z : ℤ)^k := by
  cases v with
  | ofNat a =>
    rw [slide,Nat.shiftLeft_eq,pow_mul]
    change (↑(a * z^k) : ℤ) = (↑a : ℤ) * (z:ℤ)^k
    rw [Nat.cast_mul,Nat.cast_pow]
  | negSucc a =>
    rw [slide,Nat.shiftLeft_eq,pow_mul]
    change -(↑((a+1) * z^k) : ℤ) = -((↑(a+1 : ℕ)) : ℤ) * (z:ℤ)^k
    rw [Nat.cast_mul,Nat.cast_pow,neg_mul]

private def block (k : ℕ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => slide k (block k f n) + f n

private lemma block_eq (k : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    block k f n = ∑ i ∈ Finset.range n, f i * ((z:ℤ)^k)^(n-1-i) := by
  induction n with
  | zero => rw [block,Finset.range_zero,Finset.sum_empty]
  | succ n ih =>
    rw [block,slide_eq,ih,Finset.sum_range_succ,Finset.sum_mul,
      show n+1-1-n=0 by omega,pow_zero,mul_one]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have := Finset.mem_range.mp hi
    rw [show n+1-1-i=n-1-i+1 by omega,pow_succ,mul_assoc]

private def packed (K : ℕ → ℕ → ℤ) :=
  block 45 (fun j => slide (j+1) (block 1 (fun i => K i j) (45-j))) 45

private lemma packed_eq (K : ℕ → ℕ → ℤ) :
    packed K = B2.evalZ z (UV.slab 44 (fun j i => K i j)) := by
  rw [packed,block_eq,B2.evalZ,UV.slab,B2.sum_pairs,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [slide_eq,block_eq,pow_one,Finset.sum_mul,Finset.sum_mul,List.map_map,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hjt := Finset.mem_range.mp hj
  have := Finset.mem_range.mp hi
  simp only [Function.comp_apply,mul_assoc,← pow_mul,← pow_add]
  congr 2
  unfold UV.index UV.topDigit
  omega

private def rowMass (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rowMass f n + (f n).natAbs

private def norm (K : ℕ → ℕ → ℤ) :=
  ((List.range 45).map (fun j => rowMass (fun i => K i j) (45-j))).sum

private lemma norm_eq (K : ℕ → ℕ → ℤ) :
    norm K = B2.massP (UV.slab 44 (fun j i => K i j)) := by
  have eq (f : ℕ → ℤ) (n : ℕ) : rowMass f n = ∑ i ∈ Finset.range n, (f i).natAbs := by
    induction n with
    | zero => simp [rowMass]
    | succ n ih => rw [rowMass,ih,Finset.sum_range_succ]
  rw [norm,UV.slab,B2.mass_flat]
  apply congrArg List.sum
  refine List.map_congr_left fun j _ => ?_
  rw [eq,B2.massP,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rfl

def alphaPack (s : ℕ) : ℤ := packed (N4.alpha s)
theorem alpha_spec (s : ℕ) (_h : 1 ≤ s) (_h' : s ≤ 8) :
    alphaPack s = B2.evalZ z (UV.slab 44 (fun j i => N4.alpha s i j)) :=
  packed_eq _

def betaPack (s : ℕ) : ℤ := packed (N4.beta s)
theorem beta_spec (s : ℕ) (_h : 1 ≤ s) (_h' : s < 8) :
    betaPack s = B2.evalZ z (UV.slab 44 (fun j i => N4.beta s i j)) :=
  packed_eq _

def corrPack (s : ℕ) : ℤ := packed (N4.corr s)
theorem corr_spec (s : ℕ) (_h : 1 ≤ s) (_h' : s < 8) :
    corrPack s = B2.evalZ z (UV.slab 44 (fun j i => N4.corr s i j)) :=
  packed_eq _

def rightPack (s : ℕ) : ℤ := packed (N4.right s)
theorem right_spec (s : ℕ) (_h : 1 ≤ s) (_h' : s < 8) :
    rightPack s = B2.evalZ z (UV.slab 44 (fun j i => N4.right s i j)) :=
  packed_eq _

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
private theorem alphaCertified : ∀ i : Fin 8,
    norm (N4.alpha (i.val+1)) ≤ 2^(936-10*(i.val+1)) := by decide +kernel

theorem alpha_bound (s : ℕ) (h : 1 ≤ s) (h' : s ≤ 8) :
    B2.massP (UV.slab 44 (fun j i => N4.alpha s i j)) ≤ 2^(936-10*s) := by
  rw [← norm_eq (N4.alpha s)]
  have hh := alphaCertified ⟨s-1,by omega⟩
  change norm (N4.alpha (s-1+1)) ≤ 2^(936-10*(s-1+1)) at hh
  rwa [show s-1+1 = s by omega] at hh

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
private theorem betaCertified : ∀ i : Fin 7,
    norm (N4.beta (i.val+1)) ≤ 2^(936-10*(i.val+1)) := by decide +kernel

theorem beta_bound (s : ℕ) (h : 1 ≤ s) (h' : s < 8) :
    B2.massP (UV.slab 44 (fun j i => N4.beta s i j)) ≤ 2^(936-10*s) := by
  rw [← norm_eq (N4.beta s)]
  have hh := betaCertified ⟨s-1,by omega⟩
  change norm (N4.beta (s-1+1)) ≤ 2^(936-10*(s-1+1)) at hh
  rwa [show s-1+1 = s by omega] at hh

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
private theorem corrCertified : ∀ i : Fin 7,
    norm (N4.corr (i.val+1)) ≤ 2^(936-10*(i.val+1)) := by decide +kernel

theorem corr_bound (s : ℕ) (h : 1 ≤ s) (h' : s < 8) :
    B2.massP (UV.slab 44 (fun j i => N4.corr s i j)) ≤ 2^(936-10*s) := by
  rw [← norm_eq (N4.corr s)]
  have hh := corrCertified ⟨s-1,by omega⟩
  change norm (N4.corr (s-1+1)) ≤ 2^(936-10*(s-1+1)) at hh
  rwa [show s-1+1 = s by omega] at hh

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
private theorem rightCertified : ∀ i : Fin 7,
    norm (N4.right (i.val+1)) ≤ 2^(936-10*(i.val+1)) := by decide +kernel

theorem right_bound (s : ℕ) (h : 1 ≤ s) (h' : s < 8) :
    B2.massP (UV.slab 44 (fun j i => N4.right s i j)) ≤ 2^(936-10*s) := by
  rw [← norm_eq (N4.right s)]
  have hh := rightCertified ⟨s-1,by omega⟩
  change norm (N4.right (s-1+1)) ≤ 2^(936-10*(s-1+1)) at hh
  rwa [show s-1+1 = s by omega] at hh

end Bgp212.S4
end

section
namespace Bgp212.S4Fast
private def four (s : ℕ) : Prop :=
  alphaPack s = S4.alphaPack s ∧ betaPack s = S4.betaPack s ∧
    corrPack s = S4.corrPack s ∧ rightPack s = S4.rightPack s

private instance (s : ℕ) : Decidable (four s) := by unfold four; infer_instance

private theorem four1 : four 1 := by decide +kernel
private theorem four2 : four 2 := by decide +kernel
private theorem four3 : four 3 := by decide +kernel
private theorem four4 : four 4 := by decide +kernel
private theorem four5 : four 5 := by decide +kernel
private theorem four6 : four 6 := by decide +kernel
private theorem four7 : four 7 := by decide +kernel

private theorem eight : alphaPack 8 = S4.alphaPack 8 := by decide +kernel
private theorem matchPack (s : ℕ) (h : 1 ≤ s) (hu : s < 8) : four s := by
  interval_cases s
  · exact four1
  · exact four2
  · exact four3
  · exact four4
  · exact four5
  · exact four6
  · exact four7

theorem alpha_spec (s : ℕ) (h : 1 ≤ s) (hu : s ≤ 8) :
    alphaPack s = B2.evalZ S4.z (UV.slab 44 (fun j i => N4.alpha s i j)) := by
  refine Eq.trans ?_ (S4.alpha_spec s h hu)
  rcases hu.eq_or_lt with rfl | hlt
  · exact eight
  · exact (matchPack s h hlt).1

theorem beta_spec (s : ℕ) (h : 1 ≤ s) (hu : s < 8) :
    betaPack s = B2.evalZ S4.z (UV.slab 44 (fun j i => N4.beta s i j)) :=
  Eq.trans (matchPack s h hu).2.1 (S4.beta_spec s h hu)

theorem corr_spec (s : ℕ) (h : 1 ≤ s) (hu : s < 8) :
    corrPack s = B2.evalZ S4.z (UV.slab 44 (fun j i => N4.corr s i j)) :=
  Eq.trans (matchPack s h hu).2.2.1 (S4.corr_spec s h hu)

theorem right_spec (s : ℕ) (h : 1 ≤ s) (hu : s < 8) :
    rightPack s = B2.evalZ S4.z (UV.slab 44 (fun j i => N4.right s i j)) :=
  Eq.trans (matchPack s h hu).2.2.2 (S4.right_spec s h hu)

end Bgp212.S4Fast
end

section
namespace Bgp212.N4

def entryOK (s i j : ℕ) : Bool :=
  alpha s i j == P3.zero80 s 0 i j &&
  (if s < 8 then
    beta s i j == P3.zeroLeft s 0 i j &&
    corr s i j == P3.zeroCorrection s 0 i j &&
    right s i j == P3.zeroRight s 0 i j
  else true)

def testRange (s start len : ℕ) : Bool :=
  (List.range len).all fun u =>
    let t := start + u
    (List.range (t+1)).all fun i => entryOK s i (t-i)

theorem testRange_ok (s start len : ℕ) (checked : testRange s start len = true)
    {i j : ℕ} (hlo : start ≤ i+j) (hhi : i+j < start+len) :
    entryOK s i j = true := by
  have row := List.all_eq_true.mp checked (i+j-start) (List.mem_range.mpr (by omega))
  dsimp only at row
  rw [Nat.add_sub_of_le hlo] at row
  have h := List.all_eq_true.mp row i (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_cancel_left] at h

end Bgp212.N4
end

section
namespace Bgp212.N4

private theorem batch1_0 : testRange 1 0 26 = true := by decide +kernel
private theorem batch1_26 : testRange 1 26 10 = true := by decide +kernel
private theorem batch1_36 : testRange 1 36 9 = true := by decide +kernel

theorem verify1 (i j : ℕ) (h : i+j ≤ 44) : entryOK 1 i j = true := by
  by_cases lt26 : i+j < 26
  · exact testRange_ok 1 0 26 batch1_0 (by omega) (by omega)
  by_cases lt36 : i+j < 36
  · exact testRange_ok 1 26 10 batch1_26 (by omega) (by omega)
  exact testRange_ok 1 36 9 batch1_36 (by omega) (by omega)

end Bgp212.N4
end

section
namespace Bgp212.N4

private theorem batch2_0 : testRange 2 0 26 = true := by decide +kernel
private theorem batch2_26 : testRange 2 26 10 = true := by decide +kernel
private theorem batch2_36 : testRange 2 36 9 = true := by decide +kernel

theorem verify2 (i j : ℕ) (h : i+j ≤ 44) : entryOK 2 i j = true := by
  by_cases lt26 : i+j < 26
  · exact testRange_ok 2 0 26 batch2_0 (by omega) (by omega)
  by_cases lt36 : i+j < 36
  · exact testRange_ok 2 26 10 batch2_26 (by omega) (by omega)
  exact testRange_ok 2 36 9 batch2_36 (by omega) (by omega)

end Bgp212.N4
end

section
namespace Bgp212.N4

private theorem batch3_0 : testRange 3 0 26 = true := by decide +kernel
private theorem batch3_26 : testRange 3 26 10 = true := by decide +kernel
private theorem batch3_36 : testRange 3 36 9 = true := by decide +kernel

theorem verify3 (i j : ℕ) (h : i+j ≤ 44) : entryOK 3 i j = true := by
  by_cases lt26 : i+j < 26
  · exact testRange_ok 3 0 26 batch3_0 (by omega) (by omega)
  by_cases lt36 : i+j < 36
  · exact testRange_ok 3 26 10 batch3_26 (by omega) (by omega)
  exact testRange_ok 3 36 9 batch3_36 (by omega) (by omega)

end Bgp212.N4
end

section
namespace Bgp212.N4

private theorem batch4_0 : testRange 4 0 26 = true := by decide +kernel
private theorem batch4_26 : testRange 4 26 10 = true := by decide +kernel
private theorem batch4_36 : testRange 4 36 9 = true := by decide +kernel

theorem verify4 (i j : ℕ) (h : i+j ≤ 44) : entryOK 4 i j = true := by
  by_cases lt26 : i+j < 26
  · exact testRange_ok 4 0 26 batch4_0 (by omega) (by omega)
  by_cases lt36 : i+j < 36
  · exact testRange_ok 4 26 10 batch4_26 (by omega) (by omega)
  exact testRange_ok 4 36 9 batch4_36 (by omega) (by omega)

end Bgp212.N4
end

section
namespace Bgp212.N4

private theorem batch5_0 : testRange 5 0 26 = true := by decide +kernel
private theorem batch5_26 : testRange 5 26 10 = true := by decide +kernel
private theorem batch5_36 : testRange 5 36 9 = true := by decide +kernel

theorem verify5 (i j : ℕ) (h : i+j ≤ 44) : entryOK 5 i j = true := by
  by_cases lt26 : i+j < 26
  · exact testRange_ok 5 0 26 batch5_0 (by omega) (by omega)
  by_cases lt36 : i+j < 36
  · exact testRange_ok 5 26 10 batch5_26 (by omega) (by omega)
  exact testRange_ok 5 36 9 batch5_36 (by omega) (by omega)

end Bgp212.N4
end

section
namespace Bgp212.N4

private theorem batch6_0 : testRange 6 0 26 = true := by decide +kernel
private theorem batch6_26 : testRange 6 26 10 = true := by decide +kernel
private theorem batch6_36 : testRange 6 36 9 = true := by decide +kernel

theorem verify6 (i j : ℕ) (h : i+j ≤ 44) : entryOK 6 i j = true := by
  by_cases lt26 : i+j < 26
  · exact testRange_ok 6 0 26 batch6_0 (by omega) (by omega)
  by_cases lt36 : i+j < 36
  · exact testRange_ok 6 26 10 batch6_26 (by omega) (by omega)
  exact testRange_ok 6 36 9 batch6_36 (by omega) (by omega)

end Bgp212.N4
end

section
namespace Bgp212.N4

private theorem batch7_0 : testRange 7 0 45 = true := by decide +kernel

theorem verify7 (i j : ℕ) (h : i+j ≤ 44) : entryOK 7 i j = true := by
  exact testRange_ok 7 0 45 batch7_0 (by omega) (by omega)

end Bgp212.N4
end

section
namespace Bgp212.N4

private theorem batch8_0 : testRange 8 0 45 = true := by decide +kernel

theorem verify8 (i j : ℕ) (h : i+j ≤ 44) : entryOK 8 i j = true := by
  exact testRange_ok 8 0 45 batch8_0 (by omega) (by omega)

end Bgp212.N4
end

section
namespace Bgp212.N4

private theorem verified (s i j : ℕ) (hs : 1 ≤ s) (hu : s ≤ 8) (h : i+j ≤ 44) :
    entryOK s i j = true := by
  interval_cases s
  · exact verify1 _ _ h
  · exact verify2 _ _ h
  · exact verify3 _ _ h
  · exact verify4 _ _ h
  · exact verify5 _ _ h
  · exact verify6 _ _ h
  · exact verify7 _ _ h
  · exact verify8 _ _ h

theorem alpha_spec (s i j : ℕ) (hs : 1 ≤ s) (hu : s ≤ 8) (h : i+j ≤ 44) :
    alpha s i j = P3.zero80 s 0 i j := by
  have hv := verified s i j hs hu h
  rw [entryOK, Bool.and_eq_true] at hv
  exact eq_of_beq hv.1

private theorem other_spec (s i j : ℕ) (hs : 1 ≤ s) (hu : s < 8) (h : i+j ≤ 44) :
    (beta s i j = P3.zeroLeft s 0 i j ∧ corr s i j = P3.zeroCorrection s 0 i j) ∧
      right s i j = P3.zeroRight s 0 i j := by
  have hv := verified s i j hs hu.le h
  simp only [entryOK, hu, ite_true, Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.2

theorem beta_spec (s i j : ℕ) (hs : 1 ≤ s) (hu : s < 8) (h : i+j ≤ 44) :
    beta s i j = P3.zeroLeft s 0 i j :=
  (other_spec s i j hs hu h).1.1

theorem corr_spec (s i j : ℕ) (hs : 1 ≤ s) (hu : s < 8) (h : i+j ≤ 44) :
    corr s i j = P3.zeroCorrection s 0 i j :=
  (other_spec s i j hs hu h).1.2

theorem right_spec (s i j : ℕ) (hs : 1 ≤ s) (hu : s < 8) (h : i+j ≤ 44) :
    right s i j = P3.zeroRight s 0 i j :=
  (other_spec s i j hs hu h).2

end Bgp212.N4
end
