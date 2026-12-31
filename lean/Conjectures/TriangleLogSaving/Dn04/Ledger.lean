import Conjectures.TriangleLogSaving.Dn04.Base

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

/- Signed accounting adapted from the private lemmas of Jin, Youzhi,
   Conjectures.TriangleLogSaving.Dn06.Account. The unsigned bound there loses
   the sign needed here. We retain the exact identity before taking absolute values. -/
namespace Book

/- Count the nonzero endpoint divisors from Conjectures.TriangleLogSaving.Dc01.
   Losing the second endpoint contributes exactly the hidden indicator. -/
private lemma balance {D x : ℕ} {w : Bool} (hg : DC01.Good D x) (hmin : 4363 ≤ x.minFac)
    (h0 : 1 ≤ D) (he : w = true ↔ D < x / x.minFac) :
    (if w then (1:ℤ) else 0) =
      2 - 2*(if x.Prime then 1 else 0) - ∑ d ∈ Icc 2 D, (if d ∣ x then 1 else 0) := by
  rw [sum_boole]
  by_cases hp : x.Prime
  · have hn : w ≠ true := by
      rw [Ne,he,hp.minFac_eq,Nat.div_self hp.pos]
      exact not_lt_of_ge h0
    have hz : ((Icc 2 D).filter fun d => d ∣ x) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro d hd hd'
      obtain ⟨hl,hu⟩ := mem_Icc.mp hd
      exact ((DC01.ends_dvd hg hl hu).mp hd').1 hp
    rw [hz,card_empty,ite_eq_left hp,ite_eq_right hn]
    norm_num
  have hv : ((Icc 2 D).filter fun d => d ∣ x) = (DC01.ends D x).erase 0 := by
    ext d
    rw [mem_filter,mem_Icc,mem_erase]
    constructor
    · rintro ⟨⟨hl,hu⟩,hd⟩
      exact ⟨by omega,((DC01.ends_dvd hg hl hu).mp hd).2⟩
    · rintro ⟨h₁,h₂⟩
      have h₃ := DC01.ends_range hg hp h₂ h₁
      exact ⟨h₃,(DC01.ends_dvd hg h₃.1 h₃.2).mpr ⟨hp,h₂⟩⟩
  have hz : 0 ∈ DC01.ends D x ↔ w = true := by
    rw [he]
    have hq : 0 < x/x.minFac := Nat.div_pos
      (Nat.le_of_dvd (by have := hg.1; omega) (Nat.minFac_dvd x)) (by omega)
    simp only [DC01.ends,mem_insert,mem_singleton]
    split <;> omega
  rw [ite_eq_right hp,hv]
  have hc := DC01.ends_card hg hp
  split
  · rename_i hy
    have := card_erase_add_one (hz.mpr hy)
    omega
  · rename_i hy
    rw [erase_eq_of_notMem (mt hz.mp hy)]
    omega


/- Numerical bounds and the least-factor comparison adapted from
   Conjectures.TriangleLogSaving.Dn03.Reduction (geom, visible_factor).
   We count the visible endpoints using Conjectures.TriangleLogSaving.Dc01. -/
private lemma frame {S : Finset ℕ} (hs : S ⊆ A) {x : ℕ} (hx : x ∈ rows S) :
    DC01.Good D x ∧ 4363 ≤ x.minFac ∧ x < 41495273820 := by
  obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp hx
  obtain ⟨hl,hu,_,hc,hn⟩ := (mem_filter.mp (hs hj)).2 x hx'
  change 82990547640 ≤ 4*x at hl
  change 2*x < 82990547640 at hu
  change 82990547640 < x.minFac^3 at hc
  refine ⟨⟨by omega,by unfold D; omega,by unfold D; omega,by omega,?_⟩,?_,by omega⟩
  · rintro ⟨y,hy⟩
    rw [← hy,Nat.sqrt_eq'] at hn
    exact hn rfl
  · have h₀ : 4361 < x.minFac := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 3
      omega
    rcases (Nat.minFac_prime (show x ≠ 1 by omega)).eq_two_or_odd with h|h <;> omega

private def smallDivs : List ℕ :=
  [4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493]

/- Each seven-bit entry supplies a proper divisor when 4363+i is composite.
   The finite certificate below checks the witnesses and all remaining entries. -/
private def trial (i : ℕ) := (4376065336894197485015661590207518952500346928549030729772565056933998103878168239282316664490194811280351234313197765580006810642446953249260084050198722997038802111254071186151574316619278483821348425266622374221565035147478437345895627724250685284112783301798472110171188634569570852585728 >>> (7*i)) % 128

private lemma table :
    (List.range 139).all (fun i =>
      let p := 4363+i
      let d := trial i
      decide (2 ≤ d ∧ d < p ∧ p % d = 0) || (smallDivs.any fun q => q == p)) = true := by
  decide +kernel

private lemma exactHidden {S : Finset ℕ} (hs : S ⊆ A) {x : ℕ} (hx : x ∈ rows S) :
    hidden x = true ↔ D < x / x.minFac := by
  obtain ⟨hg,h₀,hu⟩ := frame hs hx
  change (smallDivs.any fun p => x % p == 0 && decide (D < x/p)) = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,hp,he⟩
    have hp' : 2 ≤ p := of_decide_eq_true
      (List.all_eq_true.mp (show smallDivs.all (fun a => decide (2 ≤ a)) = true by decide) p hp)
    rw [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
    have hl := Nat.minFac_le_of_dvd hp' (Nat.dvd_of_mod_eq_zero he.1)
    exact he.2.trans_le (Nat.div_le_div_left hl (by omega))
  · intro h
    have hx' : x.minFac ≤ 4501 := by
      by_contra! hn
      have hh := Nat.mul_le_mul hn h
      rw [Nat.mul_div_cancel' (Nat.minFac_dvd x)] at hh
      unfold D at hh
      omega
    have hv := List.all_eq_true.mp table (x.minFac-4363) (List.mem_range.mpr (by omega))
    dsimp only at hv
    rw [Nat.add_sub_of_le h₀,Bool.or_eq_true,List.any_eq_true] at hv
    have hm : x.minFac ∈ smallDivs := by
      rcases hv with ha|⟨y,hy,he⟩
      · obtain ⟨h1,h2,h3⟩ := of_decide_eq_true ha
        exact ((Nat.prime_def_lt'.mp (Nat.minFac_prime hg.1.ne')).2 _ h1 h2
          (Nat.dvd_of_mod_eq_zero h3)).elim
      · exact (beq_iff_eq.mp he) ▸ hy
    refine ⟨x.minFac,hm,?_⟩
    rw [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _)]
    simp [h]


private lemma flat (H : ℕ → ℤ) {S : Finset ℕ} (hs : S ⊆ A) :
    (∑ j ∈ S, (H (cell j 0) + H (cell j 1) + H (cell j 2))) = ∑ x ∈ rows S, H x := by
  have hd : (↑S : Set ℕ).PairwiseDisjoint col := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun _ h1 h2 => hij (JDN.Ledger.colIndex (hs hi) (hs hj) h1 h2)
  unfold rows
  rw [sum_biUnion hd]
  apply sum_congr rfl
  intro j _
  have hcell : Function.Injective (cell j) := by
    intro i l h
    have h' : j+k*i = j+k*l := Nat.eq_of_mul_eq_mul_left
      (by decide : 0 < 2) (Nat.add_left_cancel h)
    exact Nat.eq_of_mul_eq_mul_left (by unfold k; positivity : 0 < k) (Nat.add_left_cancel h')
  rw [col,sum_image hcell.injOn]
  have h (w : ℕ → ℤ) : (∑ i ∈ range 3, w i) = w 0 + w 1 + w 2 := by
    simp only [sum_range_succ,sum_range_zero,zero_add]
  exact (h (fun i => H (cell j i))).symm

private lemma sumCells {S : Finset ℕ} (hs : S ⊆ A) :
    (∑ j ∈ S, cost j) = ∑ x ∈ rows S, unitCost x := flat unitCost hs

private def count (S : Finset ℕ) (d : ℕ) : ℤ :=
  ((rows S).filter fun x => d ∣ x).card

private lemma total {S : Finset ℕ} (hs : S ⊆ A) :
    (∑ j ∈ S, cost j) = (rows S).card * (2:ℤ) - 2*G S - (∑ d ∈ Icc 2 D, count S d)
      - count S 4363 - count S 4373 - count S 4451 + count S 6038129 := by
  rw [sumCells hs]
  have hun (x : ℕ) (hx : x ∈ rows S) : unitCost x =
      2 - 2*(if x.Prime then (1:ℤ) else 0) - (∑ d ∈ Icc 2 D, if d ∣ x then 1 else 0)
      - (if 4363 ∣ x then 1 else 0) - (if 4373 ∣ x then 1 else 0)
      - (if 4451 ∣ x then 1 else 0) + (if 6038129 ∣ x then 1 else 0) := by
    obtain ⟨hg,hx₀,_⟩ := frame hs hx
    have hb := balance hg hx₀ (by unfold D; omega) (exactHidden hs hx)
    rw [unitCost,hb]
    simp only [Nat.dvd_iff_mod_eq_zero]
  rw [sum_congr rfl hun]
  simp only [sum_add_distrib,sum_sub_distrib]
  rw [sum_comm (s := rows S) (t := Icc 2 D), ← mul_sum]
  simp only [sum_const, nsmul_eq_mul,sum_boole,count,G]


private lemma signedTotal {S T : Finset ℕ} (hs : S ⊆ A) (ht : T ⊆ A) (h : same S T) :
    (∑ j ∈ S, cost j) - (∑ j ∈ T, cost j) = 2 * ((G T : ℤ) - (G S : ℤ)) := by
  have hc (d : ℕ) (hd : d ∈ Icc 1 D) : Book.count S d = Book.count T d :=
    congrArg Int.ofNat (h d hd)
  have hsize : (rows S).card = (rows T).card := by
    simpa using h 1 (mem_Icc.mpr ⟨le_rfl,by unfold D; omega⟩)
  have hsum : (∑ d ∈ Icc 2 D, Book.count S d) = ∑ d ∈ Icc 2 D, Book.count T d := by
    apply sum_congr rfl
    intro d hd
    obtain ⟨hl,hr⟩ := mem_Icc.mp hd
    exact hc d (mem_Icc.mpr ⟨by omega,hr⟩)
  rw [total hs,total ht,hsize,hsum,hc 4363 (mem_Icc.mpr ⟨by decide,by unfold D; omega⟩),
    hc 4373 (mem_Icc.mpr ⟨by decide,by unfold D; omega⟩),
    hc 4451 (mem_Icc.mpr ⟨by decide,by unfold D; omega⟩),
    hc 6038129 (mem_Icc.mpr ⟨by decide,by unfold D; omega⟩)]
  rw [mul_sub]
  abel

private lemma signedList (w : ℕ → ℤ) (S T : Finset ℕ) (ks : List ℕ) (hn : ks.Nodup)
    (cover : ∀ j ∈ U S T, w j ≠ 0 → j ∈ ks) :
    (ks.map fun j => w j * sign S T j).sum = (∑ j ∈ S, w j) - (∑ j ∈ T, w j) := by
  let Z := ks.toFinset ∪ (S ∪ T)
  have hs : (Z.filter (· ∈ S)) = S := by
    ext j
    simp only [Z, mem_filter, mem_union]
    tauto
  have ht : (Z.filter (· ∈ T)) = T := by
    ext j
    simp only [Z, mem_filter, mem_union]
    tauto
  rw [← List.sum_toFinset _ hn]
  calc
    _ = ∑ j ∈ Z, w j * sign S T j := by
      apply sum_subset (show ks.toFinset ⊆ Z from subset_union_left)
      intro j _ hj
      by_cases h : j ∈ U S T
      · have hw : w j = 0 := by
          by_contra hn'
          exact hj (List.mem_toFinset.mpr (cover j h hn'))
        rw [hw,zero_mul]
      · simp only [U,mem_union,mem_sdiff] at h
        have he : j ∈ S ↔ j ∈ T := by tauto
        simp [sign,he]
    _ = _ := by
      simp only [sign,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib]
      rw [← sum_filter,← sum_filter,hs,ht]

private def colWeight (d j : ℕ) : ℤ :=
  ((col j).filter fun x => d ∣ x).card

private lemma colWeight_sum (d : ℕ) {S : Finset ℕ} (hs : S ⊆ A) :
    (∑ j ∈ S, colWeight d j) = Book.count S d := by
  have hd : (↑S : Set ℕ).PairwiseDisjoint col := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun _ h1 h2 => hij (JDN.Ledger.colIndex (hs hi) (hs hj) h1 h2)
  have e : (∑ j ∈ S, ∑ x ∈ col j, (if d ∣ x then (1:ℤ) else 0)) =
      ∑ x ∈ rows S, (if d ∣ x then (1:ℤ) else 0) := by
    rw [rows,sum_biUnion hd]
  simpa only [sum_boole,colWeight,Book.count] using e

end Book

open Book in
lemma degree {S T : Finset ℕ} (H : Hyp S T) {d : ℕ} {ks : List ℕ}
    (hd : d ∈ Icc 1 D) (ht : tracked d ks) (hn : ks.Nodup)
    (hu : ks.all (fun j => decide (((col j).filter fun x => d ∣ x).card = 1)) = true) :
    (ks.map (sign S T)).sum = 0 := by
  have cover (j : ℕ) (hj : j ∈ U S T) (hw : colWeight d j ≠ 0) : j ∈ ks := by
    have hn' : ((col j).filter fun x => d ∣ x).Nonempty := by
      apply card_pos.mp
      apply Nat.pos_of_ne_zero
      intro e
      exact hw (by rw [colWeight,e,Nat.cast_zero])
    obtain ⟨x,hx⟩ := hn'
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ht S T H j hj i (mem_range.mp hi) he
  have he : ks.map (sign S T) = ks.map (fun j => colWeight d j * sign S T j) := by
    apply List.map_congr_left
    intro j hj
    have hw := of_decide_eq_true (List.all_eq_true.mp hu j hj)
    rw [colWeight,hw,Nat.cast_one,one_mul]
  rw [he,signedList (colWeight d) S T ks hn cover,colWeight_sum d H.hs,
    colWeight_sum d H.ht]
  exact sub_eq_zero.mpr (congrArg Int.ofNat (H.hd d hd))

/- As in JDN.limit_inequality (Dn06.Decode), discharge the zero and pinned
   columns using Dn06.Projection, now retaining the coefficient at each target. -/
lemma gap {S T : Finset ℕ} (H : Hyp S T) :
    (target.map fun j => cost j * sign S T j).sum = 2 * ((G T : ℤ) - (G S : ℤ)) := by
  have hn : target.Nodup := by decide +kernel
  rw [← Book.signedTotal H.hs H.ht H.hd]
  apply Book.signedList cost S T target hn
  intro j hj hc
  apply List.mem_toFinset.mp
  refine (discharge H.hs H.ht H.hd discharged hj hc ?_).1
  have hja := ForkCert.active H.hs H.ht hj
  apply certified_cost (mem_range.mp (mem_filter.mp hja).1)
  rcases source mate checkedRows fork_sound H.hs H.ht H.hd hj hc with a|b|⟨i,hi,he⟩
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr (sw6038129 checkedRows j hja i hi he))

end JD4
end
