import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Cycles
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Bridge

open Finset Function
noncomputable section
namespace SunLow
variable {α : Type} [DecidableEq α] (f : α → α)

def cyc (x : α) := (range (minimalPeriod f x)).image (fun i => f^[i] x)

lemma cyc_card (x : α) : (cyc f x).card = minimalPeriod f x := by
  rw [cyc,card_image_of_injOn,card_range]
  intro i hi j hj he
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hi) (mem_range.mp hj)).mp he

lemma cyc_mem (x : α) (hx : x ∈ periodicPts f) (y : α) :
    y ∈ cyc f x ↔ y ∈ periodicOrbit f x := by
  rw [mem_periodicOrbit_iff hx,cyc,mem_image]
  constructor
  · exact fun ⟨n,_,h⟩ => ⟨n,h⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n % minimalPeriod f x,mem_range.mpr
      (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hx)),iterate_mod_minimalPeriod_eq⟩

variable (hp : ∀ x, x ∈ periodicPts f)
    (hf : ∀ n : ℕ, 0 < n → {x | IsPeriodicPt f n x}.Finite)

def pts (hf : ∀ n : ℕ, 0 < n → {x | IsPeriodicPt f n x}.Finite) (n : ℕ) : Finset α := by
  classical
  exact if h : 0 < n then (hf n h).toFinset else ∅

lemma pts_mem {n : ℕ} (hn : 0 < n) (x : α) :
    x ∈ pts f hf n ↔ (cyc f x).card ∣ n := by
  simp [pts,hn,cyc_card,isPeriodicPt_iff_minimalPeriod_dvd]

def eff (hf : ∀ n : ℕ, 0 < n → {x | IsPeriodicPt f n x}.Finite) (n : ℕ) : Finset (Multiset α) := by
  classical
  let A := (range (n+1)).biUnion (pts f hf)
  exact (n • A.val).powerset.toFinset.filter (fun D => D.card = n ∧
    ∀ x y, y ∈ cyc f x → D.count x = D.count y)

include hp in
lemma eff_mem (n : ℕ) (D : Multiset α) :
    D ∈ eff f hf n ↔ D.card = n ∧ ∀ x y, y ∈ cyc f x → D.count x = D.count y := by
  classical
  rw [eff,mem_filter,Multiset.mem_toFinset,Multiset.mem_powerset]
  refine and_iff_right_of_imp ?_
  rintro ⟨hd,he⟩
  apply Multiset.le_iff_count.mpr
  intro x
  by_cases hx : x ∈ D
  · have hsub : cyc f x ⊆ D.toFinset := by
      intro y hy
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
        ((Multiset.count_pos.mpr hx).trans_eq (he x y hy)))
    have hb := (card_le_card hsub).trans (D.toFinset_card_le.trans_eq hd)
    have hpos : 0 < (cyc f x).card := by
      rw [cyc_card]
      exact minimalPeriod_pos_of_mem_periodicPts (hp x)
    let A := (range (n+1)).biUnion (pts f hf)
    have ha : x ∈ A := mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hb),
      (pts_mem f hf hpos x).mpr dvd_rfl⟩
    have hc (k : ℕ) : (k • A.val).count x = k := by
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul,Multiset.count_add,ih,Multiset.count_eq_one_of_mem A.nodup ha]
    exact ((Multiset.count_le_card x D).trans_eq hd).trans_eq (hc n).symm
  · rw [Multiset.count_eq_zero_of_notMem hx]
    exact Nat.zero_le _

def fromPeriods (hp : ∀ x, x ∈ periodicPts f)
    (hf : ∀ n : ℕ, 0 < n → {x | IsPeriodicPt f n x}.Finite) : OrbitData α where
  orbit := cyc f
  self x := (cyc_mem f x (hp x) x).mpr (self_mem_periodicOrbit (hp x))
  same x y hy := by
    obtain ⟨n,rfl⟩ := (mem_periodicOrbit_iff (hp x)).mp ((cyc_mem f x (hp x) y).mp hy)
    ext z
    rw [cyc_mem f _ (hp _) z,cyc_mem f _ (hp _) z,periodicOrbit_apply_iterate_eq (hp x) n]
  divisors := eff f hf
  memD := eff_mem f hp hf
  points := pts f hf
  memP _ hn := pts_mem f hf hn

end SunLow
