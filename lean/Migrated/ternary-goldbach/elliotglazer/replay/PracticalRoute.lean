import StripSelection
import StripConstants
import CoarsePartitions
open Real GoldbachEnergy
namespace GoldbachBoxes.Coarse
noncomputable section
def Slab00.desc : Slab := ⟨(22221/500),(356341/8000),900,Slab00.rows⟩
theorem Slab00.minor (num : Slab00.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (22221/500) ≤ Real.log N)
    (hb : Real.log N ≤ (356341/8000)) (hf : minorOrder N = 900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab00.desc 3542792684 27049498561804880539 (by norm_num [Slab00.desc]) (by norm_num [Slab00.desc])
    (by norm_num [Slab00.desc]) ?_ Slab00.partition num hn ?_
  · simpa only [Slab00.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap0
  · simpa [Slab00.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab01.desc : Slab := ⟨(356341/8000),(8928649999999999/200000000000000),900,Slab01.rows⟩
theorem Slab01.minor (num : Slab01.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (356341/8000) ≤ Real.log N)
    (hb : Real.log N ≤ (8928649999999999/200000000000000)) (hf : minorOrder N = 900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab01.desc 3574915026 29643620947247761395 (by norm_num [Slab01.desc]) (by norm_num [Slab01.desc])
    (by norm_num [Slab01.desc]) ?_ Slab01.partition num hn ?_
  · simpa only [Slab01.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap1
  · simpa [Slab01.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab02.desc : Slab := ⟨(8928649999999999/200000000000000),(89689/2000),900,Slab02.rows⟩
theorem Slab02.minor (num : Slab02.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (8928649999999999/200000000000000) ≤ Real.log N)
    (hb : Real.log N ≤ (89689/2000)) (hf : minorOrder N = 900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab02.desc 3639814528 35926344640661350197 (by norm_num [Slab02.desc]) (by norm_num [Slab02.desc])
    (by norm_num [Slab02.desc]) ?_ Slab02.partition num hn ?_
  · simpa only [Slab02.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap2
  · simpa [Slab02.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab03.desc : Slab := ⟨(89689/2000),(45247/1000),900,Slab03.rows⟩
theorem Slab03.minor (num : Slab03.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (89689/2000) ≤ Real.log N)
    (hb : Real.log N ≤ (45247/1000)) (hf : minorOrder N = 900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab03.desc 3772260428 52771936341614418847 (by norm_num [Slab03.desc]) (by norm_num [Slab03.desc])
    (by norm_num [Slab03.desc]) ?_ Slab03.partition num hn ?_
  · simpa only [Slab03.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap3
  · simpa [Slab03.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab04.desc : Slab := ⟨(45247/1000),(91299/2000),900,Slab04.rows⟩
theorem Slab04.minor (num : Slab04.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (45247/1000) ≤ Real.log N)
    (hb : Real.log N ≤ (91299/2000)) (hf : minorOrder N = 900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab04.desc 3908288455 76152496461626325065 (by norm_num [Slab04.desc]) (by norm_num [Slab04.desc])
    (by norm_num [Slab04.desc]) ?_ Slab04.partition num hn ?_
  · simpa only [Slab04.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap4
  · simpa [Slab04.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab05.desc : Slab := ⟨(91299/2000),(11513/250),900,Slab05.rows⟩
theorem Slab05.minor (num : Slab05.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (91299/2000) ≤ Real.log N)
    (hb : Real.log N ≤ (11513/250)) (hf : minorOrder N = 900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab05.desc 4047962620 109926583955950617590 (by norm_num [Slab05.desc]) (by norm_num [Slab05.desc])
    (by norm_num [Slab05.desc]) ?_ Slab05.partition num hn ?_
  · simpa only [Slab05.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap5
  · simpa [Slab05.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab06.desc : Slab := ⟨(46051/1000),(2957213/64000),4900,Slab06.rows⟩
theorem Slab06.minor (num : Slab06.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (46051/1000) ≤ Real.log N)
    (hb : Real.log N ≤ (2957213/64000)) (hf : minorOrder N = 4900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab06.desc 22336062229 22751767460671157288 (by norm_num [Slab06.desc]) (by norm_num [Slab06.desc])
    (by norm_num [Slab06.desc]) ?_ Slab06.partition num hn ?_
  · simpa only [Slab06.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap6
  · simpa [Slab06.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab07.desc : Slab := ⟨(2957213/64000),(11590476562500001/250000000000000),4900,Slab07.rows⟩
theorem Slab07.minor (num : Slab07.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (2957213/64000) ≤ Real.log N)
    (hb : Real.log N ≤ (11590476562500001/250000000000000)) (hf : minorOrder N = 4900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab07.desc 22638164831 26222452369949954841 (by norm_num [Slab07.desc]) (by norm_num [Slab07.desc])
    (by norm_num [Slab07.desc]) ?_ Slab07.partition num hn ?_
  · simpa only [Slab07.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap7
  · simpa [Slab07.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab08.desc : Slab := ⟨(11590476562500001/250000000000000),(23336406250000003/500000000000000),4900,Slab08.rows⟩
theorem Slab08.minor (num : Slab08.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (11590476562500001/250000000000000) ≤ Real.log N)
    (hb : Real.log N ≤ (23336406250000003/500000000000000)) (hf : minorOrder N = 4900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab08.desc 23251553197 35307223535468829677 (by norm_num [Slab08.desc]) (by norm_num [Slab08.desc])
    (by norm_num [Slab08.desc]) ?_ Slab08.partition num hn ?_
  · simpa only [Slab08.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap8
  · simpa [Slab08.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab09.desc : Slab := ⟨(23336406250000003/500000000000000),(378357/8000),4900,Slab09.rows⟩
theorem Slab09.minor (num : Slab09.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (23336406250000003/500000000000000) ≤ Real.log N)
    (hb : Real.log N ≤ (378357/8000)) (hf : minorOrder N = 4900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab09.desc 24515639428 64018066534978652354 (by norm_num [Slab09.desc]) (by norm_num [Slab09.desc])
    (by norm_num [Slab09.desc]) ?_ Slab09.partition num hn ?_
  · simpa only [Slab09.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap9
  · simpa [Slab09.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab10.desc : Slab := ⟨(378357/8000),(9707650000000001/200000000000000),4900,Slab10.rows⟩
theorem Slab10.minor (num : Slab10.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (378357/8000) ≤ Real.log N)
    (hb : Real.log N ≤ (9707650000000001/200000000000000)) (hf : minorOrder N = 4900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab10.desc 27197722408 210576921509155654321 (by norm_num [Slab10.desc]) (by norm_num [Slab10.desc])
    (by norm_num [Slab10.desc]) ?_ Slab10.partition num hn ?_
  · simpa only [Slab10.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap10
  · simpa [Slab10.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab11.desc : Slab := ⟨(9707650000000001/200000000000000),(79651/1600),4900,Slab11.rows⟩
theorem Slab11.minor (num : Slab11.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (9707650000000001/200000000000000) ≤ Real.log N)
    (hb : Real.log N ≤ (79651/1600)) (hf : minorOrder N = 4900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab11.desc 30094080612 658295574802958250626 (by norm_num [Slab11.desc]) (by norm_num [Slab11.desc])
    (by norm_num [Slab11.desc]) ?_ Slab11.partition num hn ?_
  · simpa only [Slab11.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap11
  · simpa [Slab11.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab12.desc : Slab := ⟨(79651/1600),(102051/2000),4900,Slab12.rows⟩
theorem Slab12.minor (num : Slab12.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (79651/1600) ≤ Real.log N)
    (hb : Real.log N ≤ (102051/2000)) (hf : minorOrder N = 4900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab12.desc 33215833611 2063345084212930362373 (by norm_num [Slab12.desc]) (by norm_num [Slab12.desc])
    (by norm_num [Slab12.desc]) ?_ Slab12.partition num hn ?_
  · simpa only [Slab12.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap12
  · simpa [Slab12.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab13.desc : Slab := ⟨(102051/2000),(418153/8000),4900,Slab13.rows⟩
theorem Slab13.minor (num : Slab13.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (102051/2000) ≤ Real.log N)
    (hb : Real.log N ≤ (418153/8000)) (hf : minorOrder N = 4900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab13.desc 36574382275 6483466427706114074832 (by norm_num [Slab13.desc]) (by norm_num [Slab13.desc])
    (by norm_num [Slab13.desc]) ?_ Slab13.partition num hn ?_
  · simpa only [Slab13.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap13
  · simpa [Slab13.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab14.desc : Slab := ⟨(418153/8000),(214051/4000),4900,Slab14.rows⟩
theorem Slab14.minor (num : Slab14.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (418153/8000) ≤ Real.log N)
    (hb : Real.log N ≤ (214051/4000)) (hf : minorOrder N = 4900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab14.desc 40181408769 20420900907074360666815 (by norm_num [Slab14.desc]) (by norm_num [Slab14.desc])
    (by norm_num [Slab14.desc]) ?_ Slab14.partition num hn ?_
  · simpa only [Slab14.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap14
  · simpa [Slab14.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab15.desc : Slab := ⟨(214051/4000),(438051/8000),4900,Slab15.rows⟩
theorem Slab15.minor (num : Slab15.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (214051/4000) ≤ Real.log N)
    (hb : Real.log N ≤ (438051/8000)) (hf : minorOrder N = 4900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab15.desc 44048876558 64465330514098328038126 (by norm_num [Slab15.desc]) (by norm_num [Slab15.desc])
    (by norm_num [Slab15.desc]) ?_ Slab15.partition num hn ?_
  · simpa only [Slab15.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap15
  · simpa [Slab15.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def Slab16.desc : Slab := ⟨(438051/8000),(56/1),4900,Slab16.rows⟩
theorem Slab16.minor (num : Slab16.desc.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (ha : (438051/8000) ≤ Real.log N)
    (hb : Real.log N ≤ (56/1)) (hf : minorOrder N = 4900*(Real.log N)^4) : MinorBudgetAt N := by
  refine from_partition Slab16.desc 48189030400 203946384831388065718667 (by norm_num [Slab16.desc]) (by norm_num [Slab16.desc])
    (by norm_num [Slab16.desc]) ?_ Slab16.partition num hn ?_
  · simpa only [Slab16.desc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)^32=4294967296 by norm_num] using SlabConstants.cap16
  · simpa [Slab16.desc,Slab.Holds] using And.intro ha (And.intro hb hf)
def allSlabs : List Slab := [Slab00.desc,Slab01.desc,Slab02.desc,Slab03.desc,Slab04.desc,Slab05.desc,Slab06.desc,Slab07.desc,Slab08.desc,Slab09.desc,Slab10.desc,Slab11.desc,Slab12.desc,Slab13.desc,Slab14.desc,Slab15.desc,Slab16.desc]
theorem bounded_minor_of_rows (num : ∀ s ∈ allSlabs, s.ScalarProof) {N : ℝ}
    (hn : 2*10^19 ≤ N) (h56 : Real.log N ≤ 56) : MinorBudgetAt N := by
  have hN : 0<N := by linarith
  by_cases hsplit : N < 10^20
  · have left := log_floor_two_e19 hn
    have right := (Real.log_le_log hN hsplit.le).trans split_log_bounds.2
    have hf : minorOrder N = 900*(Real.log N)^4 := by simp [minorOrder,hsplit]
    by_cases stop : Real.log N ≤ (356341/8000)
    · exact Slab00.minor (num Slab00.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (8928649999999999/200000000000000)
    · exact Slab01.minor (num Slab01.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (89689/2000)
    · exact Slab02.minor (num Slab02.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (45247/1000)
    · exact Slab03.minor (num Slab03.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (91299/2000)
    · exact Slab04.minor (num Slab04.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    exact Slab05.minor (num Slab05.desc (by simp [allSlabs])) hn (by linarith only [left]) (by linarith only [right]) hf
  · have left := split_log_bounds.1.trans (Real.log_le_log (by norm_num) (le_of_not_gt hsplit))
    have right := h56
    have hf : minorOrder N = 4900*(Real.log N)^4 := by simp [minorOrder,hsplit]
    by_cases stop : Real.log N ≤ (2957213/64000)
    · exact Slab06.minor (num Slab06.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (11590476562500001/250000000000000)
    · exact Slab07.minor (num Slab07.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (23336406250000003/500000000000000)
    · exact Slab08.minor (num Slab08.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (378357/8000)
    · exact Slab09.minor (num Slab09.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (9707650000000001/200000000000000)
    · exact Slab10.minor (num Slab10.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (79651/1600)
    · exact Slab11.minor (num Slab11.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (102051/2000)
    · exact Slab12.minor (num Slab12.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (418153/8000)
    · exact Slab13.minor (num Slab13.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (214051/4000)
    · exact Slab14.minor (num Slab14.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    by_cases stop : Real.log N ≤ (438051/8000)
    · exact Slab15.minor (num Slab15.desc (by simp [allSlabs])) hn (by linarith only [left]) stop hf
    replace left := (lt_of_not_ge stop).le
    clear stop
    exact Slab16.minor (num Slab16.desc (by simp [allSlabs])) hn (by linarith only [left]) (by linarith only [right]) hf
#print axioms bounded_minor_of_rows
end
end GoldbachBoxes.Coarse
