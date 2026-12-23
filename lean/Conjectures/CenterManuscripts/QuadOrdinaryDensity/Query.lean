import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Mask
import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Tables
import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Pool

/- Apache-2.0. The tested prime list is evaluated separately. -/
namespace OrdinaryQ

theorem keep_iff {p : ℕ} (h : p ≤ 961) :
    keep p = true ↔ 2 < p ∧ p.Prime := by
  refine ⟨fun e => ?_,fun e => keep_prime e.2 e.1⟩
  unfold keep at e
  rw [Bool.and_eq_true,List.all_eq_true] at e
  have hp : 2 < p := by simpa using e.1
  refine ⟨hp,?_⟩
  by_contra hn
  have hf := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hf' : p.minFac < 49 := by nlinarith
  have hpr := Nat.minFac_prime (show p ≠ 1 by omega)
  have hm : ∀ i : Fin 49, i.val.Prime → i.val ∈ sieveList := by decide +kernel
  have he := e.2 p.minFac (hm ⟨_,hf'⟩ hpr)
  have hne : p.minFac ≠ p := by nlinarith
  have hz : Nat.mod p p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  simp [hz,hne] at he

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem pool_eq : primesTo 961 = tables.map Prod.fst := by
  have hh : (List.range 962).filter keep = tables.map Prod.fst := by decide +kernel
  rw [← hh]
  apply List.filter_congr
  intro p hp
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,keep_iff (by have := List.mem_range.mp hp; omega)]

end OrdinaryQ

/- Apache-2.0. The query list contains exactly the fresh covered primes. -/
namespace OrdinaryQ
open Finset

def Marked (B : ℕ) (F : Finset ℕ) (f : ℕ) :=
  ∀ p : ℕ, p.Prime → 2 < p → (f.testBit p = true ↔ p ∈ F) ∧ (p ∣ B → p ∈ F)

theorem Marked.add {B f p : ℕ} {F : Finset ℕ} (h : Marked B F f) (hp : p.Prime) :
    Marked B (insert p F) (f ||| (1 <<< p)) ∧ Marked (B*p) (insert p F) (f ||| (1 <<< p)) := by
  constructor <;> intro q hq ho <;> obtain ⟨h1,h2⟩ := h q hq ho <;> constructor
  · simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,mem_insert,h1]; grind
  · exact fun hd => mem_insert_of_mem (h2 hd)
  · simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,mem_insert,h1]; grind
  intro hd
  rcases hq.dvd_mul.mp hd with hd|hd
  · exact mem_insert_of_mem (h2 hd)
  exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd))

theorem take_mem {p K : ℕ} {L : List ℕ} (h : L.Pairwise (· < ·)) :
    p ∈ L.takeWhile (fun q => q ≤ K) ↔ p ∈ L ∧ p ≤ K := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at h
    by_cases ha : a ≤ K
    · simp [List.takeWhile,ha,ih h.2]
      grind
    · simp [List.takeWhile,ha]
      grind

def ExactList (B : ℕ) (F : Finset ℕ) (L : List ℕ) :=
  L.Nodup ∧ ∀ p, p ∈ L ↔ Active B F p

theorem query_exact {D L : List ℕ} {B f : ℕ} {F : Finset ℕ} (hb : 0 < B) (hd : Table B D)
    (hx : Matches D L) (hm : Marked B F f) (hl : 2*D.length+1 ≤ 961) :
    ExactList B F (query L f D.length tables) := by
  let rs := tables.takeWhile (fun a => a.1 ≤ 2*D.length+1)
  have hsub : rs.Sublist tables := List.takeWhile_sublist _
  have hv (a : RowData) (ha : a ∈ rs) : valid a = true :=
    List.all_eq_true.mp tables_ok _ (hsub.subset ha)
  have hmem (p : ℕ) : p ∈ rs.map Prod.fst ↔
      (p ≤ 961 ∧ 2 < p ∧ p.Prime) ∧ p ≤ 2*D.length+1 := by
    have hh := take_mem (p:=p) (K:=2*D.length+1) (primes_sorted 961)
    rw [primes_mem,pool_eq,List.takeWhile_map] at hh
    exact hh
  constructor
  · have hh := (primes_sorted 961).imp (fun h => ne_of_lt h)
    rw [pool_eq] at hh
    exact hh.sublist (((List.filter_sublist (p:=activeRow L f) (l:=rs)).trans hsub).map Prod.fst)
  intro p
  have he : 6*B.divisors.card+1 = 2*D.length+1 := by rw [hd.2]; omega
  change p ∈ (rs.filter (activeRow L f)).map Prod.fst ↔ _
  constructor
  · intro h
    obtain ⟨⟨q,g,l⟩,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm',ht⟩ := List.mem_filter.mp ha
    obtain ⟨⟨_,ho,hp⟩,_⟩ := (hmem q).mp (List.mem_map.mpr ⟨_,hm',rfl⟩)
    change activeRow L f (q,g,l) = true at ht
    simp only [activeRow,Bool.and_eq_true,Bool.not_eq_true'] at ht
    have hnf : q ∉ F := fun e => Bool.eq_false_iff.mp ht.1 ((hm q hp ho).1.mpr e)
    have hf := mt (hm q hp ho).2 hnf
    exact ⟨hp,ho,hf,hnf,(mask_checked hd hx hp ho hf (hv _ hm')).mp ht.2⟩
  rintro ⟨hp,ho,hf,hnf,hc⟩
  have hle := cover_bound hb hp ho hc
  rw [he] at hle
  obtain ⟨⟨q,g,l⟩,ha,rfl⟩ := List.mem_map.mp ((hmem p).mpr ⟨⟨hle.trans hl,ho,hp⟩,hle⟩)
  refine List.mem_map.mpr ⟨(q,g,l),List.mem_filter.mpr ⟨ha,?_⟩,rfl⟩
  simp only [activeRow,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨Bool.eq_false_iff.mpr (mt (hm q hp ho).1.mp hnf),
    (mask_checked hd hx hp ho hf (hv _ ha)).mpr hc⟩

theorem ExactList.tail {p B : ℕ} {F : Finset ℕ} {ps : List ℕ} (h : ExactList B F (p::ps)) :
    ExactList B (insert p F) ps := by
  obtain ⟨hn,hm⟩ := h
  rw [List.nodup_cons] at hn
  refine ⟨hn.2,fun q => ?_⟩
  have h1 := hm q
  simp only [List.mem_cons,Active,mem_insert] at h1 ⊢
  grind

end OrdinaryQ
