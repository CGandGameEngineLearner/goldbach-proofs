import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.General
-- SPDX-License-Identifier: Apache-2.0

section
/-
SPDX-License-Identifier: Apache-2.0
The partition countermodel of Du, Wang and Shen, §7.
Tiling lemmas and the completion identity for multiplicative weights.
-/

open Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter

abbrev I := Fin 5
abbrev Block := Finset I
abbrev Family := Finset Block

def support (P : Family) := P.biUnion id

structure Tiling (S : Block) (P : Family) : Prop where
  pos : ∀ B ∈ P, B.Nonempty
  unique : ∀ i : I, ∀ B ∈ P, ∀ C ∈ P, i ∈ B → i ∈ C → B = C
  full : support P = S

def parts (S : Block) := univ.filter (Tiling S)

variable {S U B C : Block} {P T R : Family} {i : I}

theorem part_mem : P ∈ parts S ↔ Tiling S P := by rw [parts,mem_filter,and_iff_right (mem_univ _)]

theorem support_mem : i ∈ support P ↔ ∃ B ∈ P, i ∈ B := mem_biUnion

theorem Tiling.cover (t : Tiling S P) (hi : i ∈ S) : ∃ B ∈ P, i ∈ B :=
  support_mem.mp (t.full.symm ▸ hi)

theorem Tiling.sub (t : Tiling S P) (hb : B ∈ P) : B ⊆ S :=
  fun _ hi => t.full ▸ support_mem.mpr ⟨B,hb,hi⟩

theorem Tiling.sep (t : Tiling S P) : (P : Set Block).PairwiseDisjoint id := by
  intro B hb C hc h
  exact disjoint_left.mpr fun i hi hj => h (t.unique i B hb C hc hi hj)

theorem Tiling.sum {α : Type} [AddCommMonoid α] (t : Tiling S P) (f : I → α) :
    ∑ B ∈ P, ∑ i ∈ B, f i = ∑ i ∈ S, f i := by
  exact (sum_biUnion t.sep).symm.trans (by rw [← t.full]; rfl)

theorem Tiling.count (t : Tiling S P) : P.card ≤ S.card := by
  have he : ∑ B ∈ P, B.card = S.card :=
    (card_biUnion t.sep).symm.trans (congrArg Finset.card t.full)
  rw [← he]
  simpa using sum_le_sum (s := P) (fun B hb => show 1 ≤ B.card from card_pos.mpr (t.pos _ hb))

theorem Tiling.restrict (t : Tiling S P) (ht : T ⊆ P) : Tiling (support T) T :=
  ⟨fun _ h => t.pos _ (ht h),fun i B hb C hc => t.unique i B (ht hb) C (ht hc),rfl⟩

theorem Tiling.smaller (t : Tiling S P) (ht : T ⊆ P) : support T ⊆ S := by
  intro i hi
  obtain ⟨B,hb,h⟩ := support_mem.mp hi
  exact t.sub (ht hb) h

theorem Tiling.erase (t : Tiling S P) (ht : T ⊆ P) :
    Tiling (S \ support T) (P \ T) := by
  refine ⟨fun _ h => t.pos _ (mem_sdiff.mp h).1,
    fun i B hb C hc => t.unique i B (mem_sdiff.mp hb).1 C (mem_sdiff.mp hc).1,?_⟩
  ext i
  rw [support_mem,mem_sdiff]
  constructor
  · rintro ⟨B,hb,hi⟩
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hb
    refine ⟨t.sub hp hi,fun h => ?_⟩
    obtain ⟨C,hc,h⟩ := support_mem.mp h
    exact hn ((t.unique i B hp C (ht hc) hi h).symm ▸ hc)
  rintro ⟨hi,hn⟩
  obtain ⟨B,hb,h⟩ := t.cover hi
  exact ⟨B,mem_sdiff.mpr ⟨hb,fun ht => hn (support_mem.mpr ⟨_,ht,h⟩)⟩,h⟩

theorem Tiling.join (t : Tiling U T) (ht : U ⊆ S) (r : Tiling (S \ U) R) :
    Tiling S (T ∪ R) := by
  refine ⟨fun B h => (mem_union.mp h).elim (t.pos B) (r.pos B),?_,?_⟩
  · intro i B hb C hc hi hj
    rcases mem_union.mp hb with hB|hB <;> rcases mem_union.mp hc with hC|hC
    · exact t.unique _ _ hB _ hC hi hj
    · exact ((mem_sdiff.mp (r.sub hC hj)).2 (t.sub hB hi)).elim
    · exact ((mem_sdiff.mp (r.sub hB hi)).2 (t.sub hC hj)).elim
    · exact r.unique _ _ hB _ hC hi hj
  ext i
  rw [support_mem]
  constructor
  · rintro ⟨B,hb,hi⟩
    rcases mem_union.mp hb with h|h
    · exact ht (t.sub h hi)
    exact (mem_sdiff.mp (r.sub h hi)).1
  intro hi
  by_cases h : i ∈ U
  · obtain ⟨B,hb,hj⟩ := t.cover h
    exact ⟨B,mem_union_left _ hb,hj⟩
  obtain ⟨B,hb,hj⟩ := r.cover (mem_sdiff.mpr ⟨hi,h⟩)
  exact ⟨B,mem_union_right _ hb,hj⟩

theorem Tiling.complement (t : Tiling U T) (r : Tiling (S \ U) R) :
    (T ∪ R) \ T = R := by
  have hd : Disjoint T R := by
    refine disjoint_left.mpr fun B hb hc => ?_
    obtain ⟨i,hi⟩ := t.pos B hb
    exact (mem_sdiff.mp (r.sub hc hi)).2 (t.sub hb hi)
  ext B
  rw [mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_left h.2,
    fun h => ⟨.inr h,fun ht => disjoint_left.mp hd ht h⟩⟩

theorem singletonT (h : B.Nonempty) : Tiling B {B} := by
  refine ⟨fun C hc => (mem_singleton.mp hc).symm ▸ h,
    fun _ C hc D hd _ _ => (mem_singleton.mp hc).trans (mem_singleton.mp hd).symm,?_⟩
  simp [support]

def mass (t : ℝ) (P : Family) := ∏ B ∈ P, t*(Nat.factorial (B.card-1):ℝ)
def total (t : ℝ) (S : Block) := ∑ P ∈ parts S, mass t P

theorem complete (t : ℝ) (h : Tiling U T) (ht : U ⊆ S) :
    (∑ P ∈ parts S with T ⊆ P, mass t P) = mass t T * total t (S \ U) := by
  rw [total,mul_sum]
  have erase (P : Family) (hp : P ∈ (parts S).filter fun P => T ⊆ P) :
      P \ T ∈ parts (S \ U) := by
    rw [← h.full]
    exact part_mem.mpr ((part_mem.mp (mem_filter.mp hp).1).erase (mem_filter.mp hp).2)
  refine sum_bij (fun P _ => P \ T) erase ?_ ?_ ?_
  · intro P hp R hr he
    have hl := union_sdiff_of_subset (mem_filter.mp hp).2
    rw [he,union_sdiff_of_subset (mem_filter.mp hr).2] at hl
    exact hl.symm
  · intro R hr
    exact ⟨T ∪ R,mem_filter.mpr ⟨part_mem.mpr (h.join ht (part_mem.mp hr)),subset_union_left⟩,
      h.complement (part_mem.mp hr)⟩
  intro P hp
  have hd : Disjoint T (P \ T) := disjoint_left.mpr fun _ hb hc => (mem_sdiff.mp hc).2 hb
  unfold mass
  rw [← prod_union hd,union_sdiff_of_subset (mem_filter.mp hp).2]

end GenThree.Counter
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Signed and unsigned partition sums by exposing the block of a
distinguished label.
-/

open Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter

variable {S U B : Block} {P : Family} {i : I}

theorem parts_empty : parts ∅ = {∅} := by
  ext P
  rw [part_mem,mem_singleton]
  constructor
  · intro t
    refine eq_empty_iff_forall_notMem.mpr fun B h => ?_
    obtain ⟨x,hx⟩ := t.pos _ h
    exact notMem_empty _ (t.sub h hx)
  rintro rfl
  exact ⟨by simp,by simp,by simp [support]⟩

theorem total_empty (t : ℝ) : total t ∅ = 1 := by simp [total,parts_empty,mass]

theorem single_mass (t : ℝ) (B : Block) :
    mass t {B} = t*(Nat.factorial (B.card-1):ℝ) := by simp [mass]

theorem total_step (t : ℝ) (hi : i ∈ S) :
    total t S = ∑ B ∈ (S.erase i).powerset, t*(Nat.factorial B.card:ℝ)*total t (S.erase i \ B) := by
  let f := fun (B : Block) (P : Family) => if ({insert i B} : Family) ⊆ P then mass t P else 0
  have h₁ (P : Family) (hp : P ∈ parts S) :
      mass t P = ∑ B ∈ (S.erase i).powerset, f B P := by
    have ht := part_mem.mp hp
    obtain ⟨C,hc,hx⟩ := ht.cover hi
    have hy : C.erase i ∈ (S.erase i).powerset :=
      mem_powerset.mpr (erase_subset_erase _ (ht.sub hc))
    rw [sum_eq_single_of_mem _ hy]
    · simp [f,insert_erase hx,hc]
    intro B hb he
    have hn : i ∉ B := notMem_mono (mem_powerset.mp hb) (notMem_erase i S)
    have hne : insert i B ∉ P := by
      intro h
      have hh := ht.unique i _ h C hc (mem_insert_self ..) hx
      exact he ((erase_insert hn).symm.trans (congrArg (·.erase i) hh))
    simp [f,hne]
  rw [total,sum_congr rfl h₁,sum_comm]
  refine sum_congr rfl fun B hb => ?_
  have hs := mem_powerset.mp hb
  have hn := notMem_mono hs (notMem_erase i S)
  have he : insert i B ⊆ S := insert_subset hi (hs.trans (erase_subset ..))
  have hc : S \ insert i B = S.erase i \ B := by
    ext x
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  unfold f
  rw [← sum_filter,complete t (singletonT (insert_nonempty i B)) he,single_mass,
    card_insert_of_notMem hn,Nat.add_sub_cancel,hc]

theorem total_rec (t : ℝ) (hi : i ∈ S) (v : ℕ → ℝ)
    (ih : ∀ U ⊂ S, total t U = v U.card) :
    let r := (S.erase i).card
    total t S = ∑ j ∈ range (r+1), (r.choose j:ℝ)*(t*(Nat.factorial j:ℝ)*v (r-j)) := by
  let r := (S.erase i).card
  let f := fun j => t*(Nat.factorial j:ℝ)*v (r-j)
  have he (B : Block) (hb : B ∈ (S.erase i).powerset) :
      t*(Nat.factorial B.card:ℝ)*total t (S.erase i \ B) = f B.card := by
    rw [ih _ (Finset.ssubset_of_subset_of_ssubset Finset.sdiff_subset (erase_ssubset hi)),
      card_sdiff_of_subset (mem_powerset.mp hb)]
  rw [total_step t hi,sum_congr rfl he,sum_powerset_apply_card f]
  simp only [nsmul_eq_mul]
  rfl

def alternating (r : ℕ) : ℝ := if r = 0 then 1 else if r = 1 then -1 else 0

theorem fac_id {j r : ℕ} (hj : j ≤ r) :
    (r.choose j : ℝ) * (Nat.factorial j:ℝ) * (Nat.factorial (r-j) : ℝ) =
      (Nat.factorial r:ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj

theorem unsigned_rec (r : ℕ) :
    (∑ j ∈ range (r+1), (r.choose j:ℝ)*(1*(Nat.factorial j:ℝ)*Nat.factorial (r-j))) =
      (Nat.factorial (r+1):ℝ) := by
  have he (j : ℕ) (hj : j ∈ range (r+1)) :
      (r.choose j:ℝ)*(1*(Nat.factorial j:ℝ)*Nat.factorial (r-j)) = Nat.factorial r := by
    rw [one_mul,← mul_assoc,fac_id (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_range,Nat.factorial_succ,Nat.cast_mul]

theorem signed_rec (r : ℕ) :
    (∑ j ∈ range (r+1), (r.choose j:ℝ)*(-1*(Nat.factorial j:ℝ)*alternating (r-j))) =
      alternating (r+1) := by
  cases r with
  | zero => simp [alternating]
  | succ r =>
    have hh := fac_id (Nat.le_succ r)
    rw [(show r+1-r=1 by omega),Nat.factorial_one,Nat.cast_one,mul_one] at hh
    rw [sum_range_succ,sum_range_succ]
    have h (j : ℕ) (hj : j ∈ range r) : alternating (r+1-j) = 0 := by
      have := mem_range.mp hj
      exact (ite_eq_right (by omega : r+1-j ≠ 0)).trans (ite_eq_right (by omega : r+1-j ≠ 1))
    rw [sum_eq_zero fun j hj => by rw [h j hj,mul_zero,mul_zero],(show r+1-r=1 by omega),
      Nat.sub_self,Nat.choose_self]
    simp only [alternating,show r+1+1 ≠ 0 by omega,show r+1+1 ≠ 1 by omega,
      Nat.one_ne_zero,↓reduceIte,Nat.cast_one]
    linarith

theorem totals (S : Block) :
    total 1 S = (Nat.factorial S.card : ℝ) ∧ total (-1) S = alternating S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h,total_empty,alternating]
    have he : (S.erase i).card+1 = S.card := card_erase_add_one hi
    have h₁ := total_rec 1 hi (fun r => Nat.factorial r) (fun _ h => (ih _ h).1)
    have h₂ := total_rec (-1) hi alternating (fun _ h => (ih _ h).2)
    exact ⟨h₁.trans ((unsigned_rec _).trans (by rw [he])),h₂.trans ((signed_rec _).trans (by rw [he]))⟩

end GenThree.Counter
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Realising the partition lattice with squarefree polynomial products.
A single choice of prime is used throughout for each degree.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter
open FlatThree SliceShift

def degreeOf (m : I → ℕ) (B : Block) := ∑ i ∈ B, m i

structure Labels (n : ℕ) (S : Block) (m : I → ℕ) : Prop where
  root : 0 ∈ S
  sum : degreeOf m S = n
  size : ∀ i ∈ S, n < 6 * m i ∧ 3 * m i < n
  distinct : ∀ B ⊆ S, ∀ C ⊆ S, degreeOf m B = degreeOf m C → B = C

def Table (n : ℕ) (q : ℕ → R) := ∀ j ≤ n, n < 6*j → q j ∈ primes j

def stone (m : I → ℕ) (q : ℕ → R) (B : Block) := q (degreeOf m B)
def stones (m : I → ℕ) (q : ℕ → R) (P : Family) := P.image (stone m q)
def atom (m : I → ℕ) (q : ℕ → R) (P : Family) := rad (stones m q P)

variable {n : ℕ} {S U V B C : Block} {P T : Family} {m : I → ℕ} {q : ℕ → R} {d : R}

theorem dSingle (m : I → ℕ) (i : I) : degreeOf m {i} = m i := sum_singleton ..

theorem Labels.nn (a : Labels n S m) : S.Nonempty := ⟨0,a.root⟩

theorem Labels.pos (a : Labels n S m) : 0 < n := by
  have := a.size 0 a.root
  omega

theorem Labels.range (a : Labels n S m) (hb : B ⊆ S) (hn : B.Nonempty) :
    degreeOf m B ≤ n ∧ n < 6 * degreeOf m B := by
  obtain ⟨i,hi⟩ := hn
  have hx : m i ≤ degreeOf m B := single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hi
  have := (a.size _ (hb hi)).1
  exact ⟨(sum_le_sum_of_subset (f := m) hb).trans_eq a.sum,by omega⟩

theorem Labels.two (a : Labels n S m) (hb : B ⊆ S) (hl : 3 * degreeOf m B ≤ 2*n) :
    2 ≤ (S \ B).card := by
  have he : degreeOf m (S \ B) + degreeOf m B = n :=
    (sum_sdiff (f := m) hb).trans a.sum
  by_contra! hc
  by_cases hz : (S \ B).card = 0
  · have : degreeOf m (S \ B) = 0 := by rw [card_eq_zero.mp hz,degreeOf,sum_empty]
    have := a.pos
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (S \ B).card = 1 by omega)
  have := (a.size i ((show S \ B ⊆ S from sdiff_subset) (hi.symm ▸ mem_singleton_self _))).2
  rw [hi,dSingle] at he
  omega

theorem Labels.small (a : Labels n S m) (hb : B ⊆ S) (hl : 9 * degreeOf m B ≤ 2*n) :
    B.card ≤ 1 := by
  by_contra! hc
  obtain ⟨i,hi,j,hj,h⟩ := one_lt_card.mp hc
  have h₁ := (a.size _ (hb hi)).1
  have h₂ := (a.size _ (hb hj)).1
  have h₃ : degreeOf m {i,j} ≤ degreeOf m B :=
    sum_le_sum_of_subset (insert_subset hi (singleton_subset_iff.mpr hj))
  rw [degreeOf,sum_pair h] at h₃
  omega

theorem Labels.member (a : Labels n S m) (b : Table n q) (hb : B ⊆ S) (hn : B.Nonempty) :
    stone m q B ∈ primes (degreeOf m B) :=
  b _ (a.range hb hn).1 (a.range hb hn).2

theorem Labels.deg (a : Labels n S m) (b : Table n q) (hb : B ⊆ S) (hn : B.Nonempty) :
    (stone m q B).natDegree = degreeOf m B :=
  (prime_mem.mp (a.member b hb hn)).2.1

theorem Labels.inj (a : Labels n S m) (b : Table n q) (hb : B ⊆ S) (hn : B.Nonempty)
    (hc : C ⊆ S) (hn' : C.Nonempty) (e : stone m q B = stone m q C) : B = C :=
  a.distinct _ hb _ hc ((a.deg b hb hn).symm.trans
    ((congrArg natDegree e).trans (a.deg b hc hn')))

theorem Labels.stonesInj (a : Labels n S m) (b : Table n q) (t : Tiling U P) (hu : U ⊆ S) :
    Set.InjOn (stone m q) (P : Set Block) :=
  fun B hb C hc => a.inj b ((t.sub hb).trans hu) (t.pos B hb) ((t.sub hc).trans hu) (t.pos C hc)

theorem Labels.pr (a : Labels n S m) (b : Table n q) (t : Tiling U P) (hu : U ⊆ S) :
    Primes (stones m q P) := by
  intro p hp
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hp
  have h := prime_mem.mp (a.member b ((t.sub hb).trans hu) (t.pos B hb))
  exact ⟨h.2.2,h.1⟩

theorem Labels.atomDeg (a : Labels n S m) (b : Table n q) (t : Tiling U P) (hu : U ⊆ S) :
    (atom m q P).natDegree = degreeOf m U := by
  rw [atom,(a.pr b t hu).deg,len,stones,sum_image (a.stonesInj b t hu)]
  exact (sum_congr rfl fun B hb => a.deg b ((t.sub hb).trans hu) (t.pos _ hb)).trans (t.sum m)

theorem Labels.atomMem (a : Labels n S m) (b : Table n q) (t : Tiling S P) :
    atom m q P ∈ M n :=
  mMem.mpr ⟨(a.pr b t Subset.rfl).mon,(a.atomDeg b t Subset.rfl).trans a.sum⟩

theorem Labels.atomMu (a : Labels n S m) (b : Table n q) (t : Tiling S P) :
    mu (atom m q P) = (-1:ℝ)^P.card := by
  rw [atom,(a.pr b t Subset.rfl).mu_eq,SliceShift.sign,stones,
    card_image_of_injOn (a.stonesInj b t Subset.rfl)]

theorem Labels.dvd (a : Labels n S m) (b : Table n q) (r : Tiling U T) (hu : U ⊆ S)
    (t : Tiling S P) : atom m q T ∣ atom m q P ↔ T ⊆ P := by
  have h := a.pr b t Subset.rfl
  rw [atom,atom,(a.pr b r hu).dvd h.mon.ne_zero,h.inv]
  refine ⟨fun he B hb => ?_,fun hsub => image_mono _ hsub⟩
  obtain ⟨C,hc,hx⟩ := mem_image.mp (he (mem_image_of_mem (stone m q) hb))
  exact a.inj b (t.sub hc) (t.pos C hc) ((r.sub hb).trans hu) (r.pos B hb) hx ▸ hc

theorem Labels.lift (a : Labels n S m) (b : Table n q) (t : Tiling S P) (hd : d.Monic)
    (he : d ∣ atom m q P) : ∃ T ⊆ P, atom m q T = d := by
  have h := a.pr b t Subset.rfl
  have hs : fac d ⊆ stones m q P :=
    (fac_mono h.mon.ne_zero he).trans (subset_of_eq h.inv)
  let T := P.filter fun B => stone m q B ∈ fac d
  have ht : stones m q T = fac d := by
    ext p
    constructor
    · intro hp
      obtain ⟨B,hb,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hb).2
    intro hp
    obtain ⟨B,hb,rfl⟩ := mem_image.mp (hs hp)
    exact mem_image.mpr ⟨B,mem_filter.mpr ⟨hb,hp⟩,rfl⟩
  exact ⟨T,filter_subset _ _,by rw [atom,ht,fac_inv hd (h.sf.squarefree_of_dvd he)]⟩

theorem oneStone (m : I → ℕ) (q : ℕ → R) (B : Block) :
    atom m q {B} = stone m q B := by simp [atom,stones,rad]

theorem Tiling.whole (t : Tiling S P) (h : S ∈ P) : P = {S} := by
  ext B
  rw [mem_singleton]
  refine ⟨fun hb => ?_,fun he => he.symm ▸ h⟩
  obtain ⟨i,hi⟩ := t.pos B hb
  exact t.unique i B hb _ h hi (t.sub hb hi)

theorem Tiling.singletonSupport {i : I} (t : Tiling {i} P) : P = {{i}} := by
  obtain ⟨B,hb,hi⟩ := t.cover (mem_singleton_self _)
  exact t.whole (show {i} ∈ P from Subset.antisymm (t.sub hb) (singleton_subset_iff.mpr hi) ▸ hb)

theorem Labels.toPrime (a : Labels n S m) (b : Table n q) (t : Tiling S P)
    (hd : d ∈ primes n) (e : atom m q P = d) : P = {S} := by
  have hm := prime_mem.mp hd
  have hd' : d ∈ fac (atom m q P) := by
    rw [e,fac_mem hm.1.ne_zero]
    exact ⟨hm.2.2,hm.1,dvd_refl d⟩
  rw [atom,(a.pr b t Subset.rfl).inv] at hd'
  obtain ⟨B,hb,he⟩ := mem_image.mp hd'
  have h := a.deg b (t.sub hb) (t.pos B hb)
  rw [he,hm.2.1] at h
  have heq := a.distinct B (t.sub hb) S Subset.rfl (h.symm.trans a.sum.symm)
  exact t.whole (heq ▸ hb)

theorem Labels.short (a : Labels n S m) (b : Table n q) (hd : d.Monic)
    (hl : 9 * d.natDegree ≤ 2*n) (hn : d ≠ 1) (t : Tiling S P)
    (he : d ∣ atom m q P) : ∃ i ∈ S, q (m i) = d := by
  obtain ⟨T,ht,rfl⟩ := a.lift b t hd he
  have hu := t.smaller ht
  have r := t.restrict ht
  rw [a.atomDeg b r hu] at hl
  have h₁ := a.small hu hl
  have h₂ : (support T).card ≠ 0 := by
    intro hz
    have ht₀ : T.card = 0 := Nat.eq_zero_of_le_zero (r.count.trans_eq hz)
    exact hn (by rw [card_eq_zero.mp ht₀]; simp [atom,stones,rad])
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (support T).card = 1 by omega)
  have hi' := hu (hi.symm ▸ mem_singleton_self i)
  rw [hi] at r
  exact ⟨i,hi',by rw [r.singletonSupport,oneStone,stone,dSingle]⟩

end GenThree.Counter
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Three tests on a single partition measure. The signed divisor
test is supported on the unit and single labels in the short range.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter
open FlatThree

def coeffOf (S : Block) (P : Family) : ℝ := -mass (-1) P / (Nat.factorial (S.card-1):ℝ)
def charge (S : Block) (m : I → ℕ) (q : ℕ → R) (F : R) :=
  ∑ P ∈ parts S, if atom m q P = F then coeffOf S P else 0

def multiples (n : ℕ) (d : R) := (M n).filter fun F => d ∣ F

variable {n : ℕ} {S U B : Block} {P T : Family} {m : I → ℕ} {q : ℕ → R} {d : R} {i : I}

theorem fac_pos (k : ℕ) : 0 < (Nat.factorial k:ℝ) := by exact_mod_cast Nat.factorial_pos k

theorem coeff_full (S : Block) : coeffOf S {S} = 1 := by
  rw [coeffOf,single_mass,neg_one_mul,neg_neg,div_self (fac_pos _).ne']

theorem Labels.chargePrime (a : Labels n S m) (b : Table n q) (h : d ∈ primes n) :
    charge S m q d = if q n = d then 1 else 0 := by
  have hs : {S} ∈ parts S := part_mem.mpr (singletonT a.nn)
  rw [charge,sum_eq_single_of_mem _ hs,oneStone,stone,a.sum,coeff_full]
  exact fun P hp hne => ite_eq_right fun he => hne (a.toPrime b (part_mem.mp hp) h he)

theorem Labels.transfer (a : Labels n S m) (b : Table n q) (d : R) (w : R → ℝ) :
    ∑ F ∈ multiples n d, w F * charge S m q F =
      ∑ P ∈ parts S with d ∣ atom m q P, w (atom m q P) * coeffOf S P := by
  simp only [charge,mul_sum]
  rw [sum_comm,sum_filter]
  refine sum_congr rfl fun P hp => ?_
  simp only [mul_ite,mul_zero,sum_ite_eq,multiples,mem_filter,
    a.atomMem b (part_mem.mp hp),true_and]

theorem Labels.chargePlain (a : Labels n S m) (b : Table n q) (hd : d.Monic)
    (hl : 3 * d.natDegree ≤ 2*n) :
    ∑ F ∈ multiples n d, charge S m q F = 0 := by
  have hh := a.transfer b d (fun _ => 1)
  simp only [one_mul] at hh
  rw [hh]
  by_cases h : ∃ P ∈ parts S, d ∣ atom m q P
  · obtain ⟨P,hp,he⟩ := h
    have t := part_mem.mp hp
    obtain ⟨T,ht,rfl⟩ := a.lift b t hd he
    have hu := t.smaller ht
    have r := t.restrict ht
    rw [a.atomDeg b r hu] at hl
    have h₂ := a.two hu hl
    rw [filter_congr fun P hP => a.dvd b r hu (part_mem.mp hP)]
    simp only [coeffOf,← sum_div,sum_neg_distrib,complete (-1) r hu,(totals _).2]
    rw [alternating,ite_eq_right (by omega),ite_eq_right (by omega),mul_zero,neg_zero,zero_div]
  rw [filter_eq_empty_iff.mpr]
  · exact sum_empty
  exact fun P hp he => h ⟨P,hp,he⟩

theorem Labels.muCoeff (a : Labels n S m) (b : Table n q) (t : Tiling S P) :
    mu (atom m q P) * coeffOf S P =
      -mass 1 P / (Nat.factorial (S.card-1):ℝ) := by
  have he : mass (-1) P = (-1:ℝ)^P.card * mass 1 P := by
    simp only [mass,prod_mul_distrib,prod_const,one_mul]
  rw [a.atomMu b t,coeffOf,he,← mul_div_assoc,mul_neg,← mul_assoc,← mul_pow]
  simp

theorem Labels.chargeSigned (a : Labels n S m) (b : Table n q) (d : R) :
    ∑ F ∈ multiples n d, mu F * charge S m q F =
      -(∑ P ∈ parts S with d ∣ atom m q P, mass 1 P) / (Nat.factorial (S.card-1):ℝ) := by
  rw [a.transfer b d mu,← sum_neg_distrib,sum_div]
  exact sum_congr rfl fun P hp => a.muCoeff b (part_mem.mp (mem_filter.mp hp).1)

theorem Labels.chargeUnit (a : Labels n S m) (b : Table n q) :
    ∑ F ∈ multiples n 1, mu F * charge S m q F = -(S.card:ℝ) := by
  rw [a.chargeSigned b,filter_true_of_mem (fun _ _ => one_dvd _)]
  have hfac : (Nat.factorial S.card:ℝ) = S.card * (Nat.factorial (S.card-1):ℝ) := by
    have h := card_pos.mpr a.nn
    have he := Nat.factorial_succ (S.card-1)
    rw [Nat.sub_add_cancel h] at he
    exact_mod_cast he
  change -total 1 S / _ = _
  rw [(totals _).1,hfac,neg_div,mul_div_cancel_right₀ _ (fac_pos _).ne']

theorem Labels.chargeLabel (a : Labels n S m) (b : Table n q) (hi : i ∈ S) :
    ∑ F ∈ multiples n (q (m i)), mu F * charge S m q F = -1 := by
  have ht : ({i}:Block) ⊆ S := singleton_subset_iff.mpr hi
  have r := singletonT (singleton_nonempty i)
  have he (P : Family) (hp : P ∈ parts S) : q (m i) ∣ atom m q P ↔ ({{i}} : Family) ⊆ P := by
    have h := a.dvd b r ht (part_mem.mp hp)
    rwa [oneStone,stone,dSingle] at h
  rw [a.chargeSigned b,filter_congr he,complete 1 r ht,single_mass,(totals _).1,
    card_sdiff_of_subset ht,card_singleton]
  simp [neg_div,div_self (fac_pos _).ne']

def spot (q : ℕ → R) (d : R) (j : ℕ) : ℝ := if q j = d then 1 else 0

theorem Labels.chargeShort (a : Labels n S m) (b : Table n q) (hd : d.Monic)
    (hl : 9 * d.natDegree ≤ 2*n) (hn : d ≠ 1) :
    ∑ F ∈ multiples n d, mu F * charge S m q F = -∑ i ∈ S, spot q d (m i) := by
  by_cases h : ∃ i ∈ S, q (m i) = d
  · obtain ⟨i,hi,rfl⟩ := h
    rw [a.chargeLabel b hi,sum_eq_single_of_mem i hi]
    · simp [spot]
    intro j hj hj'
    refine ite_eq_right fun he => hj' ?_
    have hh := a.inj b (singleton_subset_iff.mpr hj) (singleton_nonempty j)
      (singleton_subset_iff.mpr hi) (singleton_nonempty i) (by rwa [stone,stone,dSingle,dSingle])
    exact singleton_injective hh
  have he (P : Family) (hp : P ∈ parts S) : ¬ d ∣ atom m q P :=
    fun he => h (a.short b hd hl hn (part_mem.mp hp) he)
  rw [a.chargeSigned b,filter_eq_empty_iff.mpr he,sum_empty,neg_zero,zero_div]
  exact neg_zero.symm.trans (congrArg Neg.neg (sum_eq_zero fun i hi => show spot q d (m i) = 0 from
    ite_eq_right (fun he => h ⟨i,hi,he⟩))).symm

end GenThree.Counter
end
end
