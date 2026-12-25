import Conjectures.BenGreen.InverseSieveExceptions.SievePart010

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- CrossSwitch
/-!
Reindexing the signed difference sum by the exact frequency at the next root.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

def Within (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) :=
  ∀ l, 0 < Z.mass l ∧
    ∀ r r' i, i < d.L → d.ψ i ≠ 0 → Z.coeff d l i r ≠ 0 → Z.coeff d l i r' ≠ 0 →
      ∀ s : ℤ, s ≠ 0 → switchCell (Z.mass l) (Z.diff r r') i s → s ∈ S

def switched (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (l : I)
    (r r' : Item Γ a b n m S E) (s : ℤ) :=
  ∑ i ∈ range d.L, if switchCell (Z.mass l) (Z.diff r r') i s then Z.jump d l r r' i else 0

lemma switch_at (hs : j ∈ S) (hu : 0 < Z.mass l) (hi : i < d.L)
    (he : switchCell (Z.mass l) (Z.diff r r') i j) :
    Z.switched d l r r' j = Z.jump d l r r' i := by
  rw [switched,sum_eq_single_of_mem i (mem_range.mpr hi),ite_eq_left he]
  intro k _ hk
  exact ite_eq_right (fun h => hk (switch_unique_left hu (d.freq.size _ hs).1 h he))

lemma Within.moves (h : Z.Within d) (l : I) (r r' : Item Γ a b n m S E) :
    (∑ i ∈ range d.L, Z.moves d l r r' i) = ∑ s : S, Z.switched d l r r' s := by
  have hh : (∑ s : S, Z.switched d l r r' s) = ∑ s ∈ S, Z.switched d l r r' s :=
    sum_attach S (Z.switched d l r r')
  rw [hh]
  have hu := (h l).1
  refine switch_sum (N:=Z.diff r r') hu (fun j hj => (d.freq.size j hj).1) _ _ ?_ ?_ ?_
  · intro i hi hz
    rw [Sweep.moves] at hz
    split at hz
    · rename_i he
      have hp : 0 < i := Nat.pos_of_ne_zero fun hh => he.2 (by
        have ht := he.1;simp only [hh,zero_mul,Nat.cast_zero,zero_dvd_iff] at ht;exact ht)
      obtain ⟨s,hs,hc⟩ := switch_exists hp he.2 he.1
      obtain ⟨hψ,hl,hr⟩ := jump_ne hz
      exact ⟨s,(h l).2 r r' i hi hψ hl hr s hs hc,hc⟩
    · contradiction
  · intro s _ hz
    obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hz
    split at he
    · exact ⟨i,mem_range.mp hi,‹_›⟩
    · contradiction
  · intro i hi s hs he
    rw [switch_at hs hu hi he,Sweep.moves,ite_eq_left (switch_dvd hu (d.freq.size _ hs).1 he)]

theorem Within.cross_eq (h : Z.Within d) :
    Z.cross d =
      Z.fixed.integral fun l => ∑ r, ∑ r', (Z.wt d r:ℂ)*Z.wt d r' *
        ∑ s : S, Z.switched d l r r' s := by
  rw [Z.cross_eq d]
  simp_rw [h.moves]

end Sweep

end
end Inverse47

-- CrossCoprime
/-!
On a nonzero switch the two surviving free products are automatically coprime.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

lemma high_coprime {w : Giant} (hh : High w H) (hz : j ≠ 0) (hj : j.natAbs ≤ H) :
    IsCoprime (w.size:ℤ) j := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  exact ((ZMod.isUnit_iff_coprime _ _).mp
    (giant_unit w (Int.natAbs_pos.mpr hz) (hj.trans_lt (height_prime hh).1)
      (hj.trans_lt (height_prime hh).2))).symm

lemma nat_int {u v : ℕ} : IsCoprime (u:ℤ) v ↔ u.Coprime v := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]

lemma Ready.cut (h : Z.Ready d) (hn : Z.coeff d l i r ≠ 0) : d.N ≤ d.H := by
  obtain ⟨k,s,ht,_⟩ := Packet.choose_term hn
  have hx : (Z.F l r.1).active k := ⟨s,_,_,_,(Packet.live_term ht).2.1⟩
  exact ((h.sound _ _).valid k k hx hx s s (Equiv.refl _) (Equiv.refl _)).1.cut

lemma Good.size_all (hg : Z.Good d l r i) (hc : d.N ≤ d.H) (s : S) :
    IsCoprime (Z.size r:ℤ) s.val := by
  obtain ⟨h₁,h₂⟩ := d.freq.size _ s.property
  rw [size,blockSize,Int.natCast_mul]
  exact (high_coprime (d.mix.high _) h₁ (h₂.trans hc)).mul_left
    (coprime_freq d.freq hg.split.2.2 hg.large_split.2 s)

lemma Good.join (hg : Z.Good d l r i) (hc : d.N ≤ d.H) {s : S}
    (he : switchCell (Z.mass l) (Z.diff r r') i s) :
    (Z.size r).Coprime (Z.size r') := by
  have hc' := nat_int.mpr hg.size_coprime
  rw [Nat.cast_mul,mul_comm (i:ℤ)] at hc'
  have hh := (hg.size_all hc s).mul_right hc'
  rw [←he.2,diff,sub_eq_add_neg,←neg_mul] at hh
  exact nat_int.mp hh.of_add_mul_right_right.of_mul_right_right

lemma free_disjoint (hp : primeList (Z.pieces r))
    (hc : (Z.size r).Coprime (Z.size r')) : Disjoint (Z.pieces r) (Z.pieces r') := by
  have hh := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).2).2
  have hv := (inputNZ_iff hp).mpr (nat_int.mpr hh)
  exact disjoint_left.mpr fun q hq hq' => hv q hq (by rw [Int.cast_natCast,massOf_zero hq'])

lemma mass_disjoint (hp : primeList U) (hc : (massOf U).Coprime (massOf P)) :
    Disjoint U P := by
  have hv := (inputNZ_iff hp).mpr (nat_int.mpr hc)
  exact disjoint_left.mpr fun q hq hq' => hv q hq (by rw [Int.cast_natCast,massOf_zero hq'])

end Sweep

end
end Inverse47

-- CrossJoin
/-!
Geometry of the newly joined lists. Dormant primes drop out of the ordinary transforms.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

def join (Z : Sweep S a b n m α I E) (l : I) (z w : E) : Pieces :=
  ⟨Z.held l,Z.pivot l,Z.rest z,Z.rest w⟩

def newP (Z : Sweep S a b n m α I E) (l : I) (z w : E) :=
  Z.held l ∪ (Z.sleep z ∪ Z.sleep w)

def newG (Z : Sweep S a b n m α I E) (l : I) (z w : E) :=
  ((Z.join l z w).parent ∪ primeBand a b) \ Z.newP l z w

lemma newG_symm (Z : Sweep S a b n m α I E) (l : I) (z w : E) :
    Z.newG l z w = Z.newG l w z := by
  simp only [newG,newP,join,Pieces.parent,union_comm (Z.rest z),union_comm (Z.sleep z)]

lemma newG_held (Z : Sweep S a b n m α I E) (l : I) (z w : E) :
    Disjoint (Z.held l) (Z.newG l z w) :=
  disjoint_left.mpr fun _ hp he => (mem_sdiff.mp he).2 (mem_union_left _ hp)

lemma Ready.join_active (h : Z.Ready d) (hg : Z.Good d l r i)
    (hd : Disjoint (Z.pieces r) (Z.pieces r')) :
    ∀ p ∈ Z.pieces r, p ∈ Z.G l r.1 ↔ p ∈ Z.newG l r.1 r'.1 := by
  intro p hp
  have hD := disjoint_right.mp hg.held (mem_union_right _ hp)
  have hn : p ∉ Z.sleep r'.1 := fun hs => disjoint_left.mp hd hp (mem_union_left _ (h.asleep _ hs))
  have he : p ∈ Z.C l r.1 ∪ primeBand a b := (mem_union.mp hp).elim
    (fun h => mem_union_left _ (mem_union_right _ (mem_union_right _ h)))
    (fun h => mem_union_right _ (bulkValues_sub _ h))
  have he' : p ∈ (Z.join l r.1 r'.1).parent ∪ primeBand a b := (mem_union.mp hp).elim
    (fun h => mem_union_left _ (inL h))
    (fun h => mem_union_right _ (bulkValues_sub _ h))
  rw [G,newG,mem_sdiff,mem_sdiff,and_iff_right he,and_iff_right he',newP,
    mem_union,mem_union,or_iff_left hn,or_iff_right hD]

lemma Good.safe (hg : Z.Good d l r i) (hk : Z.Good d l r' i)
    (hd : Disjoint (Z.pieces r) (Z.pieces r')) :
    SafeParts d.N (Z.join l r.1 r'.1) := by
  have h₁ := disjoint_union_right.mp hg.held
  have h₂ := disjoint_union_right.mp hk.held
  have sub : (Z.join l r.1 r'.1).parent ∪ (Z.join l r.1 r'.1).U ⊆
      Z.total l r ∪ Z.total l r' := by
    simp only [total_eq,pieces,Sweep.join,Pieces.parent]
    intro p hp
    simp only [mem_union] at hp ⊢
    tauto
  refine ⟨(hg.prime.union hk.prime).mono sub,fun p hp =>
    (mem_union.mp (sub hp)).elim (hg.large p) (hk.large p),?_,?_,?_⟩
  · exact disjoint_union_right.mpr ⟨h₁.2.mono_right subset_union_left,h₂.2.mono_right subset_union_left⟩
  · exact hd.mono subset_union_left subset_union_left
  · exact disjoint_union_right.mpr ⟨h₁.1.symm,disjoint_union_right.mpr
      ⟨hg.sep.mono_right subset_union_left,hk.sep.mono_right subset_union_left⟩⟩

end Sweep

end
end Inverse47

-- CrossBlocks
/-!
The two free transforms become a single full transform with the newly held group dormant.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

def freeFT (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (l : I) (i : ℕ) (r : Item Γ a b n m S E) :=
  blockFT d.A (lightCut d.X) r.2.2.1.val (Z.pieces r) (Z.G l r.1)
    (massOf (Z.held l)*(i*Z.mass l)) (freq r)

def heldFT (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (l : I) (i : ℕ) (r : Item Γ a b n m S E) :=
  smallFT d.A (Z.held l) (Z.G l r.1) (i*Z.mass l*Z.size r) (freq r)

def joinedFT (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (l : I) (r r' : Item Γ a b n m S E) (j : ℤ) :=
  fullFT d.A (lightCut d.X) r.2.2.1.val r'.2.2.1.val
    (Z.held l ∪ (Z.pieces r ∪ Z.pieces r')) (Z.newG l r.1 r'.1) j

lemma Ready.reverse (h : Z.Ready d) (hg : Z.Good d l r i) (hk : Z.Good d l r' i)
    (hc : (Z.size r).Coprime (Z.size r')) (he : switchCell (Z.mass l) (Z.diff r r') i j) :
    Z.freeFT d l i r * conj (Z.freeFT d l i r') = Z.joinedFT d l r r' j := by
  have hd := free_disjoint hg.split.2.2 hc
  have hG := h.join_active hk hd.symm
  rw [Z.newG_symm] at hG
  have hh := disjoint_union_right.mpr
    ⟨(disjoint_union_right.mp hg.held).2,(disjoint_union_right.mp hk.held).2⟩
  rw [freeFT,freeFT,block_active_congr (h.join_active hg hd),block_active_congr hG]
  refine block_reverse hg.split.2.2 hk.split.2.2
    (input_coprime hg.split.2.2 hg.right_split.2.2).symm
    (input_coprime hk.split.2.2 hk.right_split.2.2).symm
    hg.size_coprime.symm hk.size_coprime.symm hg.held_other hk.held_other hc hh hd hg.split.1
    (newG_held ..) ?_
  rw [Nat.cast_mul,mul_comm (i:ℤ)]
  exact he.2

lemma Ready.free_split (h : Z.Ready d) (hn : Z.coeff d l i r ≠ 0) :
    Disjoint (Z.rest r.1) (bulkValues r.2.2.2) := by
  obtain ⟨k,s,ht,_⟩ := Packet.choose_term hn
  have hx : (Z.F l r.1).active k := ⟨s,_,_,_,(Packet.live_term ht).2.1⟩
  have hh := ((h.sound _ _).valid k k hx hx s s (Equiv.refl _) (Equiv.refl _)).1
  exact (hh.bulkValues_free _).mono_left (fun _ hp =>
    mem_union_right _ (mem_union_right _ hp))

def bulkNat (x : Bulk a b n m) := ∏ k, (x k).val

lemma Ready.expand_size (h : Z.Ready d) (hn : Z.coeff d l i r ≠ 0) :
    Z.size r = r.2.2.1.val.size * massOf (Z.rest r.1) * bulkNat r.2.2.2 := by
  rw [size,blockSize,pieces,massOf_union (h.free_split hn),mass_values (h.good hn).inj,
    bulkNat,←mul_assoc r.2.2.1.val.size (massOf _)]

end Sweep

end
end Inverse47

-- CrossPhase
/-!
Exact expression after switching. The two ordinary held factors become the root spectator pair.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

def triple (s v w : ℤ) : NodeFrequencies := ⟨s,v,w⟩

def phase (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (l : I)
    (r r' : Item Γ a b n m S E) (j : ℤ) (i : ℕ) :=
  heldProd d.A (triple j (freq r) (freq r')) (Z.join l r.1 r'.1)
    i r.2.2.1.val.size r'.2.2.1.val.size (bulkNat r.2.2.2) (bulkNat r'.2.2.2)

def childPair (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (l : I)
    (r r' : Item Γ a b n m S E) (j : ℤ) (i : ℕ) :=
  (d.ψ i:ℂ) * (Z.mass l * (Z.phase d l r r' j i *
    (Z.coeff d l i r * conj (Z.coeff d l i r'))))

lemma Ready.phase_eq (h : Z.Ready d) (hr : Z.coeff d l i r ≠ 0) (hr' : Z.coeff d l i r' ≠ 0)
    (hd : Disjoint (Z.pieces r) (Z.pieces r')) (j : ℤ) :
    Z.heldFT d l i r * conj (Z.heldFT d l i r') = Z.phase d l r r' j i := by
  have hb := (h.good hr).safe (h.good hr') hd
  have hv : ∀ p ∈ Z.held l, p ∈ Z.G l r'.1 ↔ p ∈ Z.G l r.1 :=
    fun _ hp => iff_of_true (h.held_active (h.good hr') hp) (h.held_active (h.good hr) hp)
  rw [heldFT,heldFT,active_congr hv,h.expand_size hr,h.expand_size hr']
  exact held_transform hb (triple j (freq r) (freq r')) _ _ _ _ _
    (h.held_active (h.good hr))

lemma jump_algebra (w m a b c a' b' c' : ℂ) :
    w*(m*(a*b*c*conj (a'*b'*c'))) =
      a*conj a' * (w*(m*(b*conj b'*(c*conj c')))) := by
  simp only [map_mul]
  ring

lemma Ready.jump_eq (h : Z.Ready d) {s : S}
    (he : switchCell (Z.mass l) (Z.diff r r') i s) :
    Z.jump d l r r' i = Z.joinedFT d l r r' s * Z.childPair d l r r' s i := by
  have ha (u : Item Γ a b n m S E) :
      Z.amp d l i u = Z.freeFT d l i u * Z.heldFT d l i u * Z.coeff d l i u := rfl
  rw [jump,ha,ha,jump_algebra,childPair]
  by_cases hr : Z.coeff d l i r = 0
  · simp only [hr,zero_mul,mul_zero]
  by_cases hr' : Z.coeff d l i r' = 0
  · simp only [hr',map_zero,mul_zero]
  have hc := (h.good hr).join (h.cut hr) he
  have hd := free_disjoint (h.good hr).split.2.2 hc
  rw [h.reverse (h.good hr) (h.good hr') hc he,h.phase_eq hr hr' hd s]

lemma Ready.switched_eq (h : Z.Ready d) (l : I) (r r' : Item Γ a b n m S E) (s : S) :
    Z.switched d l r r' s = Z.joinedFT d l r r' s *
      ∑ i ∈ range d.L, if switchCell (Z.mass l) (Z.diff r r') i s then
        Z.childPair d l r r' s i else 0 := by
  rw [switched,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact h.jump_eq ‹_›
  · exact (mul_zero _).symm

end Sweep

end
end Inverse47

-- PairBulk
/-!
The two independent bulk lists form exactly the bulk list of the new tree. Products, injectivity and the reciprocal prior are preserved.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

def bulkL (x : Bulk a b (n+1) m) : Bulk a b n m := fun k => x (.inl k.1,k.2)
def bulkR (x : Bulk a b (n+1) m) : Bulk a b n m := fun k => x (.inr k.1,k.2)
def mergeBulk (x y : Bulk a b n m) : Bulk a b (n+1) m := fun k =>
  Sum.elim (fun i => x (i,k.2)) (fun i => y (i,k.2)) k.1

lemma mergeL (x y : Bulk a b n m) : bulkL (mergeBulk x y) = x := rfl
lemma mergeR (x y : Bulk a b n m) : bulkR (mergeBulk x y) = y := rfl

lemma unmerge (x : Bulk a b (n+1) m) : mergeBulk (bulkL x) (bulkR x) = x := by
  funext k
  rcases k with ⟨_|_,_⟩ <;> rfl

def bulkEquiv : Bulk a b n m × Bulk a b n m ≃ Bulk a b (n+1) m where
  toFun z := mergeBulk z.1 z.2
  invFun z := (bulkL z,bulkR z)
  left_inv _ := rfl
  right_inv := unmerge

lemma values_merge (x y : Bulk a b n m) :
    bulkValues (mergeBulk x y) = bulkValues x ∪ bulkValues y := by
  ext p
  simp only [bulkValues,mem_union,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨i|i,j⟩,h⟩
    · exact .inl ⟨(i,j),h⟩
    · exact .inr ⟨(i,j),h⟩
  · rintro (⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩)
    · exact ⟨(.inl i,j),h⟩
    · exact ⟨(.inr i,j),h⟩

lemma merge_inj {x y : Bulk a b n m} :
    Function.Injective (mergeBulk x y) ↔
      Function.Injective x ∧ Function.Injective y ∧ Disjoint (bulkValues x) (bulkValues y) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro ⟨i,j⟩ ⟨k,l⟩ he
      have he' := h (a₁:=(Sum.inl i,j)) (a₂:=(Sum.inl k,l)) he
      exact Prod.ext (Sum.inl_injective (congrArg Prod.fst he')) (congrArg (fun t : Slots (n+1) m => t.2) he')
    · rintro ⟨i,j⟩ ⟨k,l⟩ he
      have he' := h (a₁:=(Sum.inr i,j)) (a₂:=(Sum.inr k,l)) he
      exact Prod.ext (Sum.inr_injective (congrArg Prod.fst he')) (congrArg (fun t : Slots (n+1) m => t.2) he')
    · refine disjoint_left.mpr ?_
      intro p hp hq
      obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
      obtain ⟨⟨k,l⟩,_,he⟩ := mem_image.mp hq
      have he' := h (a₁:=(Sum.inl i,j)) (a₂:=(Sum.inr k,l)) (Subtype.ext he.symm)
      cases he'
  · rintro ⟨hx,hy,hd⟩ ⟨i|i,j⟩ ⟨k|k,l⟩ he
    · exact congrArg (fun z => (Sum.inl z.1,z.2)) (hx (a₁:=(i,j)) (a₂:=(k,l)) he)
    · exact (disjoint_left.mp hd (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
        (mem_image.mpr ⟨(k,l),mem_univ _,congrArg Subtype.val he.symm⟩)).elim
    · exact (disjoint_left.mp hd (mem_image.mpr ⟨(k,l),mem_univ _,rfl⟩)
        (mem_image.mpr ⟨(i,j),mem_univ _,congrArg Subtype.val he⟩)).elim
    · exact congrArg (fun z => (Sum.inr z.1,z.2)) (hy (a₁:=(i,j)) (a₂:=(k,l)) he)

end
end Inverse47

-- PairPrior
/-!
Preservation of the probability mass and of the leaf products after pairing two child lists.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

lemma merge_prod {Y : Type*} [CommMonoid Y] (g : primeBand a b → Y) (x y : Bulk a b n m) :
    (∏ k, g (mergeBulk x y k)) = (∏ k, g (x k)) * (∏ k, g (y k)) := by
  change (∏ k : (TreeLeafIndex n ⊕ TreeLeafIndex n) × Fin m, g (mergeBulk x y k)) =
    (∏ k : TreeLeafIndex n × Fin m, g (x k)) * ∏ k : TreeLeafIndex n × Fin m, g (y k)
  rw [Fintype.prod_prod_type,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
  rfl

lemma merge_prior (ha : BulkRange a b) (x y : Bulk a b n m) :
    (bulkDraws _ ha).wt (mergeBulk x y) =
      (bulkDraws _ ha).wt x * (bulkDraws _ ha).wt y :=
  merge_prod (bulkLaw ha).wt x y

lemma merge_bulk_integral (ha : BulkRange a b) (f : Bulk a b (n+1) m → ℂ) :
    (bulkDraws _ ha).integral f =
      (bulkDraws _ ha).integral fun x : Bulk a b n m =>
        (bulkDraws _ ha).integral fun y => f (mergeBulk x y) := by
  let μ := bulkDraws (Slots n m) ha
  rw [←μ.prod_integral μ (fun z => f (mergeBulk z.1 z.2))]
  refine (Fintype.sum_equiv bulkEquiv _ _ fun z => ?_).symm
  exact congrArg (fun c : ℝ => (c:ℂ)*f (mergeBulk z.1 z.2)) (merge_prior ha z.1 z.2).symm

def leaves (x : Bulk a b n m) : TreeLeafIndex n → ℤ := bulkBlockProduct (bulkInt ∘ x)

lemma leaves_prod (x : Bulk a b n m) :
    (∏ k, leaves x k) = (Sweep.bulkNat x:ℤ) := by
  rw [Sweep.bulkNat,Nat.cast_prod]
  change _ = ∏ k : TreeLeafIndex n × Fin m, ((x k).val:ℤ)
  rw [Fintype.prod_prod_type]
  rfl

end
end Inverse47

-- PairLive
/-!
A single live history yields the full block conditions, even if the sum over histories cancels.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : Packet S a b (n+1) m (α × α)}

def rawSize (Z : Sweep S a b n m α I E) (r : Item Γ a b n m S E) :=
  r.2.2.1.val.size * massOf (Z.rest r.1) * bulkNat r.2.2.2

def rawDiff (Z : Sweep S a b n m α I E) (r r' : Item Γ a b n m S E) :=
  freq r * Z.rawSize r' - freq r' * Z.rawSize r

def live (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (l : I) (r : Item Γ a b n m S E) (h : α) (s : FrequencyTree S n) (i : ℕ) :=
  (Z.F l r.1).summand d (Z.C l r.1) h s r.2.2.2 i r.2.2.1.val.size

lemma Ready.live_good (ha : Z.Ready d) (hs : frequencyRoot n s = r.2.1)
    (hn : Z.live d l r h s i ≠ 0) :
    Z.Good d l r i ∧ d.N ≤ d.H ∧ Z.size r = Z.rawSize r := by
  obtain ⟨hi,hw,ht⟩ := Packet.live_term hn
  have hx : (Z.F l r.1).active h := ⟨s,_,_,_,hw⟩
  have hv := ((ha.sound _ _).valid h h hx hx s s (Equiv.refl _) (Equiv.refl _)).1
  have hf := hv.bulkValues_free r.2.2.2
  obtain ⟨h₁,h₂⟩ := ha.separate _ _ ⟨h,hx⟩
  rw [C,disjoint_union_left,disjoint_union_left] at hf
  refine ⟨?_,hv.cut,?_⟩
  · refine ⟨?_,disjoint_union_right.mpr ⟨h₂,hf.2.1⟩,hv.all_prime _,fun _ hp =>
        hv.small_bound _ hp,hv.height,hv.top_bound _,nat_int.mp ht.clear.xy,
        fresh_values _ ht.clear.left,fresh_values _ ht.clear.right,?_,hi⟩
    · rw [pieces,←union_assoc]
      exact disjoint_union_right.mpr ⟨h₁,hf.1⟩
    · rw [freq,←hs];exact ht.integer.head.2
  · rw [size,blockSize,pieces,massOf_union hf.2.2,mass_values hi,rawSize,bulkNat,
      ←mul_assoc r.2.2.1.val.size (massOf _)]

def newTree (Z : Sweep S a b n m α I E) (l : I) (v w : E) (h k : α) :
    SplitTree (n+1) := (Z.join l v w,(Z.F l v).parts h,(Z.F l w).parts k)

def born (o : S) (s t : FrequencyTree S n) : FrequencyTree S (n+1) := (o,s,t)

lemma raw_rev (Z : Sweep S a b n m α I E) (l : I)
    (r r' : Item Γ a b n m S E) (h k : α) (o : S) {p : ℤ}
    (hs : frequencyRoot n s = r.2.1) (ht : frequencyRoot n t' = r'.2.1) :
    Reverses (born o s t') (Z.newTree l r.1 r'.1 h k)
      (leaves (mergeBulk r.2.2.2 r'.2.2.2)) r.2.2.1.val.size r'.2.2.1.val.size p ↔
      Z.rawDiff r r' = o.val * (Z.mass l * p) := by
  have hl : leftMass (I:=TreeLeafIndex n) (leaves (mergeBulk r.2.2.2 r'.2.2.2)) =
      (bulkNat r.2.2.2:ℤ) := leaves_prod r.2.2.2
  have hr : rightMass (I:=TreeLeafIndex n) (leaves (mergeBulk r.2.2.2 r'.2.2.2)) =
      (bulkNat r'.2.2.2:ℤ) := leaves_prod r'.2.2.2
  rw [Reverses,hl,hr]
  simp only [numerator,rootTriple,born,hs,ht,newTree,join,Pieces.factors,rawDiff,freq,
    rawSize,mass,Nat.cast_mul,mul_assoc]

end Sweep

end
end Inverse47

-- PairData
/-!
Algebraic interface for joining two packets. The proof of the switch needs the real weight at integer reversals only.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : E → E → Packet S a b (n+1) m (α × α)}

def raised (F : E → E → Packet S a b (n+1) m (α × α))
    (r r' : Item Γ a b n m S E) (o : S) (h k : α) (s t : FrequencyTree S n) :=
  (F r.1 r'.1).weight (h,k) (born o s t) (mergeBulk r.2.2.2 r'.2.2.2)
    r.2.2.1.val.size r'.2.2.1.val.size

def spawn (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (l : I) (F : E → E → Packet S a b (n+1) m (α × α))
    (r r' : Item Γ a b n m S E) (o : S) (h k : α) (s t : FrequencyTree S n) :=
  (F r.1 r'.1).summand d (Z.join l r.1 r'.1).parent (h,k) (born o s t)
    (mergeBulk r.2.2.2 r'.2.2.2) r.2.2.1.val.size r'.2.2.1.val.size

def pairValue (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (l : I) (r r' : Item Γ a b n m S E) (o : S) (h k : α) (s t : FrequencyTree S n)
    (i : ℕ) :=
  (d.ψ i:ℂ) * (Z.mass l * (Z.phase d l r r' o i *
    (Z.live d l r h s i * conj (Z.live d l r' k t i))))

structure Glued (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (l : I)
    (F : E → E → Packet S a b (n+1) m (α × α)) : Prop where
  mass_pos : 0 < Z.mass l
  law : ∀ v w, (F v w).draw = (Z.F l v).draw.prod (Z.F l w).draw
  tree : ∀ v w h k, (F v w).parts (h,k) = Z.newTree l v w h k
  count : ∀ v w h k, (F v w).scale (h,k) =
    Z.mass l * ((Z.F l v).scale h * (Z.F l w).scale k)
  sound : ∀ v w, (F v w).Sound d (Z.join l v w).parent (Z.newP l v w) (Z.newG l v w)
  values : ∀ (r r' : Item Γ a b n m S E) (o : S) h k s t i, i < d.L →
    frequencyRoot n s = r.2.1 → frequencyRoot n t = r'.2.1 →
    switchCell (Z.mass l) (Z.rawDiff r r') i o →
    raised F r r' o h k s t =
      if Disjoint (Z.rest r.1) (Z.rest r'.1) then
        (d.ψ i:ℂ) * ((Z.F l r.1).weight h s r.2.2.2 i r.2.2.1.val.size *
          conj ((Z.F l r'.1).weight k t r'.2.2.2 i r'.2.2.1.val.size))
      else 0
  range : ∀ (r r' : Item Γ a b n m S E) (o : S) h k s t (p : ℤ),
    frequencyRoot n s = r.2.1 → frequencyRoot n t = r'.2.1 →
    Z.rawDiff r r' = o.val * (Z.mass l*p) → raised F r r' o h k s t ≠ 0 → 0 < p ∧ p < d.L

def passes (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (l : I) (r r' : Item Γ a b n m S E) (o : S) (h k : α) (s t : FrequencyTree S n) :=
  Function.Injective (mergeBulk r.2.2.2 r'.2.2.2) ∧
  ProperTree S d.V (n+1) (born o s t) (Z.newTree l r.1 r'.1 h k) (Z.join l r.1 r'.1).parent
    (leaves (mergeBulk r.2.2.2 r'.2.2.2)) r.2.2.1.val.size r'.2.2.1.val.size

lemma pairValue_ne (hz : Z.pairValue d l r r' o h k s t' i ≠ 0) :
    Z.live d l r h s i ≠ 0 ∧ Z.live d l r' k t' i ≠ 0 := by
  have hh := right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hz))
  exact ⟨left_ne_zero_of_mul hh,fun e => right_ne_zero_of_mul hh (by rw [e,map_zero])⟩

end Sweep

end
end Inverse47

-- PairPass
/-!
A nonzero pair of history summands enforces joint injectivity and gives a proper tree at the next root.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : E → E → Packet S a b (n+1) m (α × α)}

lemma parent_union (Z : Sweep S a b n m α I E) (l : I) (r r' : Item Γ a b n m S E) :
    (Z.join l r.1 r'.1).parent ∪ bulkValues (mergeBulk r.2.2.2 r'.2.2.2) =
      Z.held l ∪ (Z.pieces r ∪ Z.pieces r') := by
  rw [values_merge]
  simp only [join,Pieces.parent,pieces,union_assoc,union_left_comm,union_comm]

lemma Good.parent_nz (hg : Z.Good d l r i) (hk : Z.Good d l r' i)
    (hc : (Z.size r).Coprime (Z.size r')) :
    inputNZ (Z.held l ∪ (Z.pieces r ∪ Z.pieces r')) r.2.2.1.val.size := by
  have hu := ((Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).1).2).symm
  exact hg.right_split.1.union (hg.right_split.2.2.union
    ((inputNZ_iff hk.split.2.2).mpr (nat_int.mpr hu)))

lemma Good.parent_clear (hg : Z.Good d l r i) (hk : Z.Good d l r' i)
    (hc : (Z.size r).Coprime (Z.size r')) (o : S) (s t : FrequencyTree S n) (h k : α) :
    ClearPair (Z.join l r.1 r'.1).parent (leaves (mergeBulk r.2.2.2 r'.2.2.2))
      r.2.2.1.val.size r'.2.2.1.val.size := by
  have hx := hg.parent_nz hk hc
  have hy := hk.parent_nz hg hc.symm
  rw [union_comm (Z.pieces r'),←Z.parent_union] at hy
  rw [←Z.parent_union] at hx
  let u : Assignment S (n+1) m := ⟨born o s t,Z.newTree l r.1 r'.1 h k,Equiv.refl _⟩
  exact sample_clear u hx hy (nat_int.mpr
    (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).1).1)

lemma Ready.parent_pass (ha : Z.Ready d)
    (hs : frequencyRoot n s = r.2.1) (ht : frequencyRoot n t' = r'.2.1)
    (he : switchCell (Z.mass l) (Z.rawDiff r r') i o)
    (hz : Z.pairValue d l r r' o h k s t' i ≠ 0) :
    Z.passes d l r r' o h k s t' ∧ Disjoint (Z.rest r.1) (Z.rest r'.1) := by
  obtain ⟨hl,hr⟩ := pairValue_ne hz
  obtain ⟨hg,hN,he₁⟩ := ha.live_good hs hl
  obtain ⟨hk,_,he₂⟩ := ha.live_good ht hr
  have hm : switchCell (Z.mass l) (Z.diff r r') i o := by
    rw [diff,he₁,he₂];exact he
  have hc := hg.join hN hm
  have hd := free_disjoint hg.split.2.2 hc
  refine ⟨⟨merge_inj.mpr ⟨hg.inj,hk.inj,hd.mono subset_union_right subset_union_right⟩,?_⟩,
    hd.mono subset_union_left subset_union_left⟩
  rw [ProperTree]
  obtain ⟨hz',hv⟩ := d.freq.size o o.property
  refine ⟨hg.parent_clear hk hc o s t' h k,
    ⟨high_coprime (d.mix.high _) hz' (hv.trans hN),high_coprime (d.mix.high _) hz' (hv.trans hN)⟩,
    i,(Z.raw_rev l r r' h k o hs ht).mpr he.2,?_,?_⟩
  · exact (Packet.live_term hl).2.2
  · exact (Packet.live_term hr).2.2

end Sweep

end
end Inverse47

-- PairView
/-!
On a joined history, the product of all observations is the held phase times both child products, with conjugation on the right.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : E → E → Packet S a b (n+1) m (α × α)}

def localView (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (l : I)
    (r : Item Γ a b n m S E) (h : α) (s : FrequencyTree S n) (i : ℕ) :=
  viewProd d.A n s ((Z.F l r.1).parts h) (Z.C l r.1) i r.2.2.1.val.size (leaves r.2.2.2)

def raisedView (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (l : I)
    (r r' : Item Γ a b n m S E) (o : S) (h k : α) (s t : FrequencyTree S n) :=
  viewProd d.A (n+1) (born o s t) (Z.newTree l r.1 r'.1 h k) (Z.join l r.1 r'.1).parent
    r.2.2.1.val.size r'.2.2.1.val.size (leaves (mergeBulk r.2.2.2 r'.2.2.2))

lemma Glued.view (g : Z.Glued d l F)
    (hs : frequencyRoot n s = r.2.1) (ht : frequencyRoot n t' = r'.2.1)
    (he : switchCell (Z.mass l) (Z.rawDiff r r') i o)
    (hw : raised F r r' o h k s t' ≠ 0) (hp : Z.passes d l r r' o h k s t') :
    Z.raisedView d l r r' o h k s t' =
      Z.phase d l r r' o i * (Z.localView d l r h s i * conj (Z.localView d l r' k t' i)) := by
  let w := born o s t'
  let e : Equiv.Perm (Slots (n+1) m) := Equiv.refl _
  have ha : (F r.1 r'.1).active (h,k) := ⟨w,_,_,_,hw⟩
  have hv := ((g.sound _ _).valid (h,k) (h,k) ha ha w w e e).1
  have hb : Arranged d.N d.t (n+1) (Z.join l r.1 r'.1).parent (Z.newTree l r.1 r'.1 h k) := by
    rw [←g.tree];exact hv.compat.one.1
  have hr := (Z.raw_rev l r r' h k o hs ht).mpr he.2
  obtain ⟨T,hm⟩ := d.mask
  have hu := hp.2.clear
  have hsub := hb.dormant_sub
  have hz : bulkNZ (dormant (n+1) (Z.newTree l r.1 r'.1 h k))
      (leaves (mergeBulk r.2.2.2 r'.2.2.2)) :=
    ((hv.sample_valid _ hp.1).1.nonzero.mono subset_union_left).mono hsub
  rw [raisedView,viewProd_succ d.freq hm _ _ _ hb
    (hu.left.small.mono hsub) (hu.right.small.mono hsub) hz hr]
  have hl : leftMass (I:=TreeLeafIndex n) (leaves (mergeBulk r.2.2.2 r'.2.2.2)) =
      (bulkNat r.2.2.2:ℤ) := leaves_prod r.2.2.2
  have hr' : rightMass (I:=TreeLeafIndex n) (leaves (mergeBulk r.2.2.2 r'.2.2.2)) =
      (bulkNat r'.2.2.2:ℤ) := leaves_prod r'.2.2.2
  have hh : rootTriple S n (born o s t') = triple o (freq r) (freq r') := by
    simp only [rootTriple,born,hs,ht,triple,freq]
  rw [hl,hr',hh];rfl

end Sweep

end
end Inverse47

-- PairSplit
/-!
A live parent has a unique restored integer. At a prescribed switch, both children inherit proper support.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : E → E → Packet S a b (n+1) m (α × α)}

lemma Glued.spawn_live (g : Z.Glued d l F) (hn : Z.spawn d l F r r' o h k s t' ≠ 0) :
    raised F r r' o h k s t' ≠ 0 ∧ Z.passes d l r r' o h k s t' := by
  obtain ⟨hi,hw,hp⟩ := Packet.live_term hn
  exact ⟨hw,hi,by rw [←g.tree];exact hp⟩

lemma Glued.has_switch (g : Z.Glued d l F)
    (hs : frequencyRoot n s = r.2.1) (ht : frequencyRoot n t' = r'.2.1)
    (hn : Z.spawn d l F r r' o h k s t' ≠ 0) :
    ∃ i < d.L, switchCell (Z.mass l) (Z.rawDiff r r') i o := by
  obtain ⟨hw,_,hp⟩ := g.spawn_live hn
  rw [ProperTree] at hp
  obtain ⟨_,_,p,hr,_,_⟩ := hp
  have he := (Z.raw_rev l r r' h k o hs ht).mp hr
  obtain ⟨h₁,h₂⟩ := g.range r r' o h k s t' p hs ht he hw
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h₁.le
  exact ⟨i,by omega,by omega,he⟩

lemma Glued.descend (g : Z.Glued d l F)
    (hs : frequencyRoot n s = r.2.1) (ht : frequencyRoot n t' = r'.2.1)
    (he : switchCell (Z.mass l) (Z.rawDiff r r') i o)
    (hp : Z.passes d l r r' o h k s t') :
    ProperTree S d.V n s ((Z.F l r.1).parts h) (Z.C l r.1) (leaves r.2.2.2)
      i r.2.2.1.val.size ∧
    ProperTree S d.V n t' ((Z.F l r'.1).parts k) (Z.C l r'.1) (leaves r'.2.2.2)
      i r'.2.2.1.val.size := by
  have hv := hp.2
  rw [ProperTree] at hv
  obtain ⟨_,_,p,hr,h₁,h₂⟩ := hv
  have hn := Int.ofNat_ne_zero.mpr g.mass_pos.ne'
  have hx : p = i := mul_left_cancel₀ hn (mul_left_cancel₀ (d.freq.size o o.property).1
    (((Z.raw_rev l r r' h k o hs ht).mp hr).symm.trans he.2))
  subst p
  exact ⟨h₁,h₂⟩

lemma Glued.disjoint (g : Z.Glued d l F)
    (hw : raised F r r' o h k s t' ≠ 0) : Disjoint (Z.rest r.1) (Z.rest r'.1) := by
  have ha : (F r.1 r'.1).active (h,k) := ⟨_,_,_,_,hw⟩
  let u := born o s t'
  let e : Equiv.Perm (Slots (n+1) m) := Equiv.refl _
  have hv := ((g.sound _ _).valid (h,k) (h,k) ha ha u u e e).1.compat.one.1
  rw [Packet.setup,g.tree,Arranged] at hv
  exact hv.2.1.lr

end Sweep

end
end Inverse47

-- PairAmplitude
/-!
Exact product of child amplitudes, on the nonzero support of the parent.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : E → E → Packet S a b (n+1) m (α × α)}

lemma live_eq (hi : Function.Injective r.2.2.2)
    (hp : ProperTree S d.V n s ((Z.F l r.1).parts h) (Z.C l r.1) (leaves r.2.2.2)
      i r.2.2.1.val.size) :
    Z.live d l r h s i =
      ((Z.F l r.1).scale h:ℂ) *
        ((Z.F l r.1).weight h s r.2.2.2 i r.2.2.1.val.size * Z.localView d l r h s i) := by
  rw [live,Packet.summand,ite_eq_left hi,Assignment.term]
  split
  · rfl
  next hn => exact (hn hp).elim

lemma Glued.spawn_eq (g : Z.Glued d l F) (hp : Z.passes d l r r' o h k s t') :
    Z.spawn d l F r r' o h k s t' =
      (Z.mass l:ℂ) * ((Z.F l r.1).scale h * ((Z.F l r'.1).scale k:ℂ)) *
      (raised F r r' o h k s t' * Z.raisedView d l r r' o h k s t') := by
  simp only [spawn,Packet.summand,ite_eq_left hp.1,Assignment.term,Packet.setup,g.tree,
    g.count]
  rw [Nat.cast_mul,Nat.cast_mul]
  split
  · rfl
  next hn => exact (hn hp.2).elim

lemma spawn_algebra (u a b c d f g h i : ℂ) (hn : conj b = b) :
    u*(a*b)*(c*(d*conj f)*(g*(h*conj i))) =
      c*(u*(g*((a*(d*h))*conj (b*(f*i))))) := by
  simp only [map_mul,hn];ring

lemma Glued.at_live (g : Z.Glued d l F) (hi : i < d.L)
    (hs : frequencyRoot n s = r.2.1) (ht : frequencyRoot n t' = r'.2.1)
    (he : switchCell (Z.mass l) (Z.rawDiff r r') i o)
    (hw : raised F r r' o h k s t' ≠ 0) (hp : Z.passes d l r r' o h k s t') :
    Z.spawn d l F r r' o h k s t' = Z.pairValue d l r r' o h k s t' i := by
  obtain ⟨hl,hr⟩ := g.descend hs ht he hp
  obtain ⟨hi₁,hi₂,_⟩ := merge_inj.mp hp.1
  rw [g.spawn_eq hp,g.view hs ht he hw hp,g.values _ _ _ _ _ _ _ _ hi hs ht he,
    ite_eq_left (g.disjoint hw),pairValue,live_eq hi₁ hl,live_eq hi₂ hr]
  exact spawn_algebra _ _ _ _ _ _ _ _ _ (map_natCast _ _)

end Sweep

end
end Inverse47

-- PairSpawn
/-!
The exact parent summand as a sum over integer restorations, including all zero cases.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : E → E → Packet S a b (n+1) m (α × α)}

lemma Glued.on_switch (g : Z.Glued d l F) (ha : Z.Ready d) (hi : i < d.L)
    (hs : frequencyRoot n s = r.2.1) (ht : frequencyRoot n t' = r'.2.1)
    (he : switchCell (Z.mass l) (Z.rawDiff r r') i o) :
    Z.spawn d l F r r' o h k s t' = Z.pairValue d l r r' o h k s t' i := by
  by_cases hz : Z.spawn d l F r r' o h k s t' = 0
  · by_cases ht' : Z.pairValue d l r r' o h k s t' i = 0
    · exact hz.trans ht'.symm
    obtain ⟨hp,hd⟩ := ha.parent_pass hs ht he ht'
    obtain ⟨hl,hr⟩ := pairValue_ne ht'
    have hw : raised F r r' o h k s t' ≠ 0 := by
      rw [g.values _ _ _ _ _ _ _ _ hi hs ht he,ite_eq_left hd]
      exact mul_ne_zero (left_ne_zero_of_mul ht') (mul_ne_zero
        (Packet.live_term hl).2.1 ((map_ne_zero conj).mpr (Packet.live_term hr).2.1))
    exact g.at_live hi hs ht he hw hp
  · obtain ⟨hw,hp⟩ := g.spawn_live hz
    exact g.at_live hi hs ht he hw hp

theorem Glued.spawn_sum (g : Z.Glued d l F) (ha : Z.Ready d)
    (hs : frequencyRoot n s = r.2.1) (ht : frequencyRoot n t' = r'.2.1) (h k : α) (o : S) :
    Z.spawn d l F r r' o h k s t' =
      ∑ i ∈ Finset.range d.L, if switchCell (Z.mass l) (Z.rawDiff r r') i o then
        Z.pairValue d l r r' o h k s t' i else 0 := by
  by_cases hz : Z.spawn d l F r r' o h k s t' = 0
  · rw [hz]
    refine (sum_eq_zero fun i hi => ?_).symm
    split
    · exact (g.on_switch ha (mem_range.mp hi) hs ht ‹_›).symm.trans hz
    · rfl
  · obtain ⟨i,hi,hc⟩ := g.has_switch hs ht hz
    rw [sum_eq_single_of_mem i (mem_range.mpr hi),ite_eq_left hc,g.on_switch ha hi hs ht hc]
    intro p _ hn
    exact ite_eq_right (fun hp => hn (switch_unique_left g.mass_pos (d.freq.size _ o.property).1 hp hc))

end Sweep

end
end Inverse47

-- LawSumPair
/-!
Products of independently integrated family sums with a common complex multiplier.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate
variable {I J H W : Type*} [Fintype I] [Fintype J] [Fintype H]

lemma Law.integral_set (μ : Law I) (s : Finset W) (f : W → I → ℂ) :
    μ.integral (fun i => ∑ x ∈ s, f x i) = ∑ x ∈ s, μ.integral (f x) := by
  simp only [Law.integral,mul_sum];rw [sum_comm]

lemma Law.integral_pair (μ : Law I) (ν : Law J) (f : I → ℂ) (g : J → ℂ) (c : ℂ) :
    c*(μ.integral f*conj (ν.integral g)) =
      (μ.prod ν).integral (fun u => c*(f u.1*conj (g u.2))) := by
  simp only [integral,Fintype.sum_prod_type,Law.prod,Complex.ofReal_mul,map_mul,map_sum,
    Complex.conj_ofReal,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma joint_sum (μ : Law I) (ν : Law J) (f : I → H → ℂ) (g : J → H → ℂ)
    (p q : H → Prop) [DecidablePred p] [DecidablePred q] (c : ℂ) :
    c*(μ.integral (fun i => ∑ s, if p s then f i s else 0)*
      conj (ν.integral fun j => ∑ t, if q t then g j t else 0)) =
    (μ.prod ν).integral (fun u => ∑ s, ∑ t,
      if p s ∧ q t then c*(f u.1 s*conj (g u.2 t)) else 0) := by
  rw [μ.integral_pair]
  refine congrArg (μ.prod ν).integral (funext fun u => ?_)
  simp only [map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  by_cases hp : p s <;> by_cases hq : q t <;> simp [hp,hq]

lemma joint_zero (μ : Law I) (f : I → H → H → ℂ) (p : Prop) [Decidable p] :
    (if p then μ.integral (fun i => ∑ s, ∑ t, f i s t) else 0) =
      μ.integral (fun i => ∑ s, ∑ t, if p then f i s t else 0) := by
  split
  · rfl
  · simp only [sum_const_zero,μ.integral_const]

end
end Inverse47

-- PairSelect
/-!
Separation of the two frequency roots and the two independent child laws in a joined coefficient.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : E → E → Packet S a b (n+1) m (α × α)}

def restricted (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (l : I) (F : E → E → Packet S a b (n+1) m (α × α))
    (r r' : Item Γ a b n m S E) (o : S) :=
  (F r.1 r'.1).draw.integral fun hk => ∑ s, ∑ t,
    if frequencyRoot n s = r.2.1 ∧ frequencyRoot n t = r'.2.1 then
      Z.spawn d l F r r' o hk.1 hk.2 s t else 0

def selected (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (l : I)
    (r r' : Item Γ a b n m S E) (o : S) (i : ℕ)
    (hk : α × α) (s t : FrequencyTree S n) :=
  if frequencyRoot n s = r.2.1 ∧ frequencyRoot n t = r'.2.1 then
    Z.pairValue d l r r' o hk.1 hk.2 s t i else 0

lemma child_sum (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (l : I) (r r' : Item Γ a b n m S E) (o : S) (i : ℕ) :
    Z.childPair d l r r' o i =
      ((Z.F l r.1).draw.prod (Z.F l r'.1).draw).integral fun hk =>
        ∑ s, ∑ t, Z.selected d l r r' o i hk s t := by
  have he := joint_sum (Z.F l r.1).draw (Z.F l r'.1).draw
    (fun h s => Z.live d l r h s i) (fun k t => Z.live d l r' k t i)
    (fun s => frequencyRoot n s = r.2.1) (fun t => frequencyRoot n t = r'.2.1)
    ((d.ψ i:ℂ) * Z.mass l * Z.phase d l r r' o i)
  simp only [mul_assoc] at he
  exact he

lemma child_change (ha : Z.Ready d) (o : S) (r r' : Item Γ a b n m S E) (l : I) (i : ℕ) :
    (if switchCell (Z.mass l) (Z.diff r r') i o then Z.childPair d l r r' o i else 0) =
    if switchCell (Z.mass l) (Z.rawDiff r r') i o then Z.childPair d l r r' o i else 0 := by
  by_cases hh : Z.coeff d l i r = 0
  · simp [childPair,hh]
  by_cases hk : Z.coeff d l i r' = 0
  · simp [childPair,hk]
  rw [diff,ha.expand_size hh,ha.expand_size hk]
  rfl

end Sweep

end
end Inverse47

-- PairCollect
/-!
The signed sum of a pair of free items equals its new full transform times the parent coefficient restricted to those two root labels.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : E → E → Packet S a b (n+1) m (α × α)}

lemma move_range {J : Type*} [Fintype J] (f : ℕ → J → J → ℂ) (L : ℕ) :
    (∑ i ∈ range L, ∑ s, ∑ t, f i s t) = ∑ s, ∑ t, ∑ i ∈ range L, f i s t := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma Glued.restrict_eq (g : Z.Glued d l F) (ha : Z.Ready d)
    (r r' : Item Γ a b n m S E) (o : S) :
    Z.restricted d l F r r' o =
      ∑ i ∈ Finset.range d.L, if switchCell (Z.mass l) (Z.rawDiff r r') i o then
        Z.childPair d l r r' o i else 0 := by
  let μ := (Z.F l r.1).draw.prod (Z.F l r'.1).draw
  let yes := fun i => switchCell (Z.mass l) (Z.rawDiff r r') i o
  let f := fun i (hk : α × α) s t =>
    if yes i then Z.selected d l r r' o i hk s t else 0
  have hr (i : ℕ) : (if switchCell (Z.mass l) (Z.rawDiff r r') i o then
      Z.childPair d l r r' o i else 0) = μ.integral fun hk => ∑ s, ∑ t, f i hk s t := by
    rw [child_sum]
    exact joint_zero μ (Z.selected d l r r' o i) (yes i)
  simp_rw [hr]
  rw [restricted,g.law,←μ.integral_set _ (fun i hk => ∑ s, ∑ t, f i hk s t)]
  refine congrArg μ.integral (funext fun hk => ?_)
  rw [move_range (fun i s t => f i hk s t)]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  by_cases ht : frequencyRoot n s = r.2.1 ∧ frequencyRoot n t = r'.2.1
  · simp only [f,yes,selected,ite_eq_left ht]
    exact g.spawn_sum ha ht.1 ht.2 _ _ _
  · simp only [f,selected,ite_eq_right ht,ite_self,sum_const_zero]

theorem Glued.switched (g : Z.Glued d l F) (ha : Z.Ready d)
    (r r' : Item Γ a b n m S E) (o : S) :
    Z.switched d l r r' o = Z.joinedFT d l r r' o * Z.restricted d l F r r' o := by
  rw [ha.switched_eq,g.restrict_eq ha]
  simp_rw [child_change ha]

end Sweep

end
end Inverse47

-- PairKeys
/-!
Summing the restricted coefficients over the two child labels gives exactly the complete root coefficient.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : E → E → Packet S a b (n+1) m (α × α)}

lemma sum_transpose {J H : Type*} [Fintype J] [Fintype H] (f : J → J → H → H → ℂ) :
    (∑ i, ∑ j, ∑ s, ∑ t, f i j s t) = ∑ s, ∑ t, ∑ i, ∑ j, f i j s t := by
  have he := sum_comm (s:=univ) (t:=univ)
    (f:=fun x : J × J => fun y : H × H => f x.1 x.2 y.1 y.2)
  simpa only [Fintype.sum_prod_type] using he

lemma sum_keys (f : FrequencyTree S n → FrequencyTree S n → ℂ) :
    (∑ i : S, ∑ j : S, ∑ s : FrequencyTree S n, ∑ t : FrequencyTree S n,
      if frequencyRoot n s = i ∧ frequencyRoot n t = j then f s t else 0) =
      ∑ s, ∑ t, f s t := by
  rw [sum_transpose]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_eq_single (frequencyRoot n s)]
  · simp
  · intro i hi
    simp [Ne.symm hi]

lemma sum_roots (f : FrequencyTree S (n+1) → ℂ) (o : S) :
    (∑ u, if frequencyRoot (n+1) u = o then f u else 0) =
      ∑ s, ∑ t, f (born o s t) := by
  change (∑ u : S × FrequencyTree S n × FrequencyTree S n,
    if u.1 = o then f u else 0) = _
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single o]
  · simp only [Fintype.sum_prod_type,↓reduceIte,born]
  · intro i hi;simp [hi]

lemma restricted_sum (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (l : I) (F : E → E → Packet S a b (n+1) m (α × α))
    (v w : E) (o : S) (x y : Γ) (u u' : Bulk a b n m) :
    (∑ j : S, ∑ k : S, Z.restricted d l F (v,j,x,u) (w,k,y,u') o) =
      (F v w).coeffAt d (Z.join l v w).parent o (mergeBulk u u') x.val.size y.val.size := by
  let μ := (F v w).draw
  let f := fun (p : α × α) s t =>
    Z.spawn d l F (v,o,x,u) (w,o,y,u') o p.1 p.2 s t
  let g := fun i j p => ∑ s, ∑ t, if frequencyRoot n s = i ∧ frequencyRoot n t = j then
    f p s t else 0
  change (∑ i, ∑ j, μ.integral (g i j)) = _
  simp_rw [←μ.integral_sum]
  refine congrArg μ.integral (funext fun p => ?_)
  rw [sum_roots]
  exact sum_keys (f p)

end Sweep

end
end Inverse47

-- PairOrder
/-!
Explicit bijection between two copies of the old free data and the new free data with a pair of child labels.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : E → E → Packet S a b (n+1) m (α × α)}

abbrev Joined (Γ : Finset Giant) (a b n m : ℕ) (S : Finset ℤ) (E : Type) :=
  E × E × S × Γ × Bulk a b n m × Bulk a b n m × Γ × S × S

def itemEquiv :
    Item Γ a b n m S E × Item Γ a b n m S E × S ≃ Joined Γ a b n m S E where
  toFun := fun ((v,j,x,u),(w,k,y,t),o) => (v,w,o,x,u,t,y,j,k)
  invFun := fun (v,w,o,x,u,t,y,j,k) => ((v,j,x,u),(w,k,y,t),o)
  left_inv _ := rfl
  right_inv _ := rfl

lemma item_rearrange (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (T : Item Γ a b n m S E → Item Γ a b n m S E → S → ℂ) :
    (∑ r, ∑ r', (Z.wt d r:ℂ)*Z.wt d r' * ∑ o, T r r' o) =
    Z.free.integral fun v => Z.free.integral fun w => ∑ o : S,
      d.ν.integral fun x => (bulkDraws _ d.band).integral fun u : Bulk a b n m =>
        (bulkDraws _ d.band).integral fun t => d.ν.integral fun y =>
          ∑ j : S, ∑ k : S, T (v,j,x,u) (w,k,y,t) o := by
  let f := fun z : Item Γ a b n m S E × Item Γ a b n m S E × S =>
    (Z.wt d z.1:ℂ)*Z.wt d z.2.1 * T z.1 z.2.1 z.2.2
  let g := fun (z : Joined Γ a b n m S E) => match z with
    | (v,w,o,x,u,t,y,j,k) =>
      (Z.free.wt v:ℂ)*(Z.free.wt w*(d.ν.wt x*((bulkDraws _ d.band).wt u*
        ((bulkDraws _ d.band).wt t*(d.ν.wt y*T (v,j,x,u) (w,k,y,t) o)))))
  have he : ∑ z, f z = ∑ z, g z := by
    refine Fintype.sum_equiv itemEquiv _ _ fun z => ?_
    rcases z with ⟨⟨v,j,x,u⟩,⟨w,k,y,t⟩,o⟩
    simp only [f,g,itemEquiv,Equiv.coe_fn_mk,wt,Complex.ofReal_mul]
    ring
  simpa only [f,g,Fintype.sum_prod_type,Law.integral,mul_sum] using he

end Sweep

end
end Inverse47

-- ExactTransfer
/-!
One exact transfer at arbitrary depth. The new packet uses two independent histories conditional on the shared compensation choices.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : E → E → Packet S a b (n+1) m (α × α)}

lemma Glued.joined (g : Z.Glued d l F) (ha : Z.Ready d) (v w : E) (o : S)
    (x y : Γ) (u t : Bulk a b n m) :
    (∑ j : S, ∑ k : S, Z.switched d l (v,j,x,u) (w,k,y,t) o) =
      (F v w).mode d (Z.join l v w).parent (Z.newG l v w) o x (mergeBulk u t) y := by
  simp_rw [g.switched ha]
  let T := Z.joinedFT d l (v,o,x,u) (w,o,y,t) o
  change (∑ j : S, ∑ k : S, T * Z.restricted d l F (v,j,x,u) (w,k,y,t) o) = _
  simp only [←mul_sum]
  rw [restricted_sum,Packet.mode]
  have hv := Z.parent_union l (v,o,x,u) (w,o,y,t)
  change (Z.join l v w).parent ∪ bulkValues (mergeBulk u t) = _ at hv
  rw [hv];rfl

def nextTotal (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (F : I → E → E → Packet S a b (n+1) m (α × α)) :=
  Z.fixed.integral fun l => Z.free.integral fun v => Z.free.integral fun w =>
    (F l v w).eta d (Z.join l v w).parent (Z.newG l v w)

variable {Y : I → E → E → Packet S a b (n+1) m (α × α)}

theorem Ready.exact_next (ha : Z.Ready d) (hs : Z.Within d) (hg : ∀ l, Z.Glued d l (Y l)) :
    Z.cross d = Z.nextTotal d Y := by
  rw [hs.cross_eq,nextTotal]
  refine congrArg Z.fixed.integral (funext fun l => ?_)
  rw [item_rearrange d Z (fun r r' o => Z.switched d l r r' o)]
  refine congrArg Z.free.integral (funext fun v => congrArg Z.free.integral (funext fun w =>
    sum_congr rfl fun o _ => congrArg d.ν.integral (funext fun x => ?_)))
  rw [merge_bulk_integral d.band]
  simp_rw [(hg l).joined ha]

theorem Ready.transfer (ha : Z.Ready d) (hs : Z.Within d) (hg : ∀ l, Z.Glued d l (Y l))
    {K₀ : ℕ} (hb : Cover d B) (hc : ∀ l, (Z.pivot l).card ≤ K₀) {Δ M : ℝ}
    (hf : FiberLoss d Z Δ)
    (hm : ∀ l z, (Z.F l z).bill * d.momentLimit n (Z.C l z) (Z.sleep z) ≤ M) :
    ‖Z.eta d‖^2 ≤ 4*2^K₀*B*(Δ*M + ‖Z.nextTotal d Y‖) := by
  rw [← ha.exact_next hs hg]
  exact ha.cross_bound hb hc hf hm

end Sweep

end
end Inverse47

-- Boxes
/-!
Finite boxes of labelled prime choices. Concatenation retains the original probability masses without conditioning away repeated primes.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


structure PrimeBox where
  Ω : Type
  fin : Fintype Ω
  Pos : Type
  len : Fintype Pos
  prior : @Law Ω fin
  label : Ω → Pos → ℕ
  inject : Function.Injective label
  prime : ∀ x i, (label x i).Prime

instance (B : PrimeBox) : Fintype B.Ω := B.fin
instance (B : PrimeBox) : Fintype B.Pos := B.len

namespace PrimeBox

abbrev nil : PrimeBox where
  Ω := Unit
  fin := inferInstance
  Pos := Empty
  len := inferInstance
  prior := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  label _ := Empty.elim
  inject := fun _ _ _ => Subsingleton.elim _ _
  prime _ i := Empty.elim i

abbrev atom (P : Finset ℕ) (hp : primeList P) (μ : Law P) : PrimeBox where
  Ω := P
  fin := inferInstance
  Pos := Unit
  len := inferInstance
  prior := μ
  label x _ := x.val
  inject := fun _ _ h => Subtype.ext (congrFun h ())
  prime x _ := hp _ x.property

abbrev add (X Y : PrimeBox) : PrimeBox where
  Ω := X.Ω × Y.Ω
  fin := inferInstance
  Pos := X.Pos ⊕ Y.Pos
  len := inferInstance
  prior := X.prior.prod Y.prior
  label x := Sum.elim (X.label x.1) (Y.label x.2)
  inject := fun _ _ h => Prod.ext
    (X.inject (funext fun i => congrFun h (.inl i)))
    (Y.inject (funext fun i => congrFun h (.inr i)))
  prime x i := Sum.rec (fun i => X.prime x.1 i) (fun i => Y.prime x.2 i) i

variable (X Y : PrimeBox)

def count := Fintype.card X.Pos
def values (x : X.Ω) := univ.image (X.label x)
def total (x : X.Ω) := ∏ i, X.label x i
def clean (x : X.Ω) := Function.Injective (X.label x)

lemma count_add : (X.add Y).count = X.count + Y.count :=
  Fintype.card_sum

lemma total_add (x : X.Ω) (y : Y.Ω) :
    (X.add Y).total (x,y) = X.total x * Y.total y :=
  Fintype.prod_sum_type (Sum.elim (X.label x) (Y.label y))

lemma values_add (x : X.Ω) (y : Y.Ω) :
    (X.add Y).values (x,y) = X.values x ∪ Y.values y := by
  ext q
  simp only [values,mem_union,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i|j,h⟩
    · exact .inl ⟨i,h⟩
    · exact .inr ⟨j,h⟩
  · rintro (⟨i,h⟩|⟨j,h⟩)
    · exact ⟨.inl i,h⟩
    · exact ⟨.inr j,h⟩

lemma clean_card (x : X.Ω) : X.clean x ↔ (X.values x).card = X.count := by
  rw [values,count,←card_univ,card_image_iff,clean]
  rw [Finset.coe_univ,Set.injOn_univ]

lemma clean_add (x : X.Ω) (y : Y.Ω) :
    (X.add Y).clean (x,y) ↔ X.clean x ∧ Y.clean y ∧ Disjoint (X.values x) (Y.values y) := by
  rw [(X.add Y).clean_card,values_add,count_add,X.clean_card,Y.clean_card]
  have h₁ : (X.values x).card ≤ X.count := card_image_le.trans_eq card_univ
  have h₂ : (Y.values y).card ≤ Y.count := card_image_le.trans_eq card_univ
  have hh := card_union_add_card_inter (X.values x) (Y.values y)
  rw [disjoint_iff_inter_eq_empty,←card_eq_zero]
  omega

lemma primes (x : X.Ω) : primeList (X.values x) := by
  intro q hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  exact X.prime x i

lemma count_le (x : X.Ω) : (X.values x).card ≤ X.count :=
  card_image_le.trans_eq card_univ

lemma total_pos (x : X.Ω) : 0 < X.total x :=
  prod_pos fun i _ => (X.prime x i).pos

lemma mass_clean {x : X.Ω} (h : X.clean x) : massOf (X.values x) = X.total x := by
  rw [values,massOf,prod_image (fun i _ j _ he => h he)]
  rfl

lemma mass_le (x : X.Ω) : massOf (X.values x) ≤ X.total x := by
  refine Nat.le_of_dvd (X.total_pos x) ?_
  exact Multiset.toFinset_prod_dvd_prod ((univ : Finset X.Pos).val.map (X.label x))

end PrimeBox

end
end Inverse47

-- BoxRepeat
/-!
The repeated-prime loss conditional on an arbitrary fixed finite set. This version is closed under concatenation and keeps the quantitative dependence on the total number of labels.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


namespace PrimeBox
variable {X Y : PrimeBox} {B K R : ℝ} {P : Finset ℕ} {p : ℕ}

def factor (X : PrimeBox) (P : Finset ℕ) (x : X.Ω) :=
  (X.total x:ℝ) * massOf P / massOf (P ∪ X.values x)

lemma factor_nn (X : PrimeBox) (P : Finset ℕ) (x : X.Ω) : 0 ≤ X.factor P x := by
  unfold factor;positivity

lemma factor_add (X Y : PrimeBox) (hp : primeList P) (x : X.Ω) (y : Y.Ω) :
    (X.add Y).factor P (x,y) = X.factor P x * Y.factor (P ∪ X.values x) y := by
  have hm : (massOf (P ∪ X.values x):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (massOf_pos (hp.union (X.primes x))).ne'
  rw [factor,total_add,values_add,←union_assoc,Nat.cast_mul,factor,factor]
  field_simp

def Sparse (X : PrimeBox) (B : ℝ) :=
  ∀ (n : ℕ) (P : Finset ℕ), primeList P → P.card + X.count ≤ n →
    X.prior.avg (X.factor P) ≤ (1+n*B)^X.count

lemma Sparse.add (h : X.Sparse B) (g : Y.Sparse B) (hb : 0 ≤ B) :
    (X.add Y).Sparse B := by
  intro n P hp hn
  rw [count_add] at hn ⊢
  rw [pow_add]
  let c := (1 + (n:ℝ)*B)^Y.count
  have hx : P.card + X.count ≤ n := by omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h n P hp hx) (by positivity))
  change (X.prior.prod Y.prior).avg ((X.add Y).factor P) ≤ _ * c
  rw [Law.prod_avg,mul_comm _ c,←X.prior.avg_mul_const]
  refine X.prior.avg_mono fun x => ?_
  simp_rw [factor_add X Y hp,Law.avg_mul_const]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (g n _ (hp.union (X.primes x)) (by
    have := X.count_le x
    have := card_union_le P (X.values x)
    omega)) (X.factor_nn _ _)

lemma nil_count : nil.count = 0 := Fintype.card_empty
lemma nil_total (x : nil.Ω) : nil.total x = 1 := by
  change (∏ i : Empty, (nil.label x i : ℕ)) = 1
  simp

lemma nil_values (x : nil.Ω) : nil.values x = ∅ := by
  ext p
  exact ⟨fun h => by obtain ⟨i,_⟩ := mem_image.mp h;exact Empty.elim i,
    fun h => (notMem_empty _ h).elim⟩

lemma sparse_nil (B : ℝ) : nil.Sparse B := by
  intro n P hp _
  have hn := Nat.cast_ne_zero (R:=ℝ) |>.mpr (massOf_pos hp).ne'
  have he : nil.factor P = fun _ => 1 := by
    funext x
    rw [factor,nil_total,nil_values,union_empty,Nat.cast_one,one_mul,div_self hn]
  rw [he,Law.avg_const,nil_count,pow_zero]

lemma atom_count (hp : primeList P) (μ : Law P) : (atom P hp μ).count = 1 :=
  Fintype.card_unit

lemma atom_values (hp : primeList P) (μ : Law P) (x : P) :
    (atom P hp μ).values x = {x.val} := by simp [values,atom]

lemma atom_total (hp : primeList P) (μ : Law P) (x : P) :
    (atom P hp μ).total x = x.val := by simp [total,atom]

end PrimeBox

end
end Inverse47

-- BoxCaps
/-!
Probability caps on labelled primes, and the average normalized weight of two independent tuples.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


namespace PrimeBox
variable {X Y : PrimeBox} {B K R : ℝ} {P : Finset ℕ} {p : ℕ}

lemma sparse_atom (hp : primeList P) (μ : Law P) (hb : 0 ≤ B)
    (hc : ∀ x, μ.wt x * x.val ≤ B) : (atom P hp μ).Sparse B := by
  intro n F hf hn
  rw [atom_count] at hn ⊢
  have he (x : P) : (atom P hp μ).factor F x = repeatFactor F x.val := by
    have hm := Nat.cast_ne_zero (R:=ℝ) |>.mpr (massOf_pos hf).ne'
    have hx : (x.val:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp _ x.property).ne_zero
    rw [factor,atom_total,atom_values,repeatFactor,union_comm,singleton_union]
    split
    · rename_i h
      rw [insert_eq_of_mem h,mul_div_cancel_right₀ _ hm]
    · rename_i h
      rw [massOf,massOf,prod_insert h,Nat.cast_mul]
      exact div_self (mul_ne_zero hx hm)
  change μ.avg (fun x => (atom P hp μ).factor F x) ≤ _
  simp only [he,pow_one]
  exact (repeatFactor_avg μ _ Subtype.val_injective hb hc F).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hb) _)

def Cap (X : PrimeBox) (B : ℝ) := ∀ x, X.prior.wt x * X.total x ≤ B

lemma Cap.add (h : X.Cap B) (g : Y.Cap K) : (X.add Y).Cap (B*K) := by
  rintro ⟨x,y⟩
  rw [total_add,Nat.cast_mul]
  change X.prior.wt x * Y.prior.wt y * _ ≤ _
  rw [mul_mul_mul_comm]
  exact mul_le_mul (h x) (g y) (mul_nonneg (Y.prior.nn y) (Nat.cast_nonneg _))
    ((mul_nonneg (X.prior.nn x) (Nat.cast_nonneg _)).trans (h x))

lemma Cap.mass (h : X.Cap B) (x : X.Ω) : X.prior.wt x * massOf (X.values x) ≤ B :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (X.mass_le x)) (X.prior.nn x)).trans (h x)

lemma nil_cap : nil.Cap 1 := by intro x;rw [nil_total,Nat.cast_one,mul_one]

lemma harmonic_eq (hp : primeList P) (hh : 0 < harmonic P) (x : P) :
    (harmonicLaw P hh).wt x * x.val = (harmonic P)⁻¹ := by
  have hn := Nat.cast_ne_zero (R:=ℝ) |>.mpr (hp _ x.property).ne_zero
  change (x.val:ℝ)⁻¹ / harmonic P * x.val = _
  rw [div_eq_mul_inv,mul_right_comm,inv_mul_cancel₀ hn,one_mul]

lemma Sparse.pair (h : X.Sparse B) (hb : 0 ≤ B) :
    X.prior.avg (fun x => X.prior.avg fun y =>
      (X.total x:ℝ)*X.total y / massOf (X.values x ∪ X.values y)) ≤
      (1+((X.count+X.count:ℕ):ℝ)*B)^(X.count+X.count) := by
  have hh := (h.add h hb) (X.count+X.count) ∅ (by simp [primeList])
    (by rw [count_add,card_empty,zero_add])
  rw [count_add] at hh
  refine le_trans (le_of_eq ?_) hh
  change _ = (X.prior.prod X.prior).avg _
  rw [Law.prod_avg]
  refine congrArg X.prior.avg (funext fun x => congrArg X.prior.avg (funext fun y => ?_))
  rw [factor,total_add,Nat.cast_mul,empty_union,values_add,show massOf ∅ = 1 by simp [massOf],
    Nat.cast_one,mul_one]

end PrimeBox

end
end Inverse47

-- Recipes
/-!
Continuous extensions of the history weights. Here gathering means putting the shared compensation choices inside the packet's history integral.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C P G : Finset ℕ} {B R : ℝ}

structure Recipe (S : Finset ℤ) (a b n m : ℕ) (α : Type) [Fintype α] where
  draw : Law α
  parts : α → SplitTree n
  scale : α → ℕ
  test : α → FrequencyTree S n → Bulk a b n m → ℝ → ℝ → ℂ

namespace Recipe

def pack (F : Recipe S a b n m α) : Packet S a b n m α where
  draw := F.draw
  parts := F.parts
  scale := F.scale
  weight h s x i j := F.test h s x i j

def gather (μ : Law β) (ρ : Law α) (F : β → Recipe S a b n m α) :
    Recipe S a b n m (β × α) where
  draw := μ.prod ρ
  parts j := (F j.1).parts j.2
  scale j := (F j.1).scale j.2
  test j := (F j.1).test j.2

variable {F : β → Recipe S a b n m α} {μ : Law β} {ρ : Law α}

lemma gather_coeff (he : ∀ v, (F v).draw = ρ) (μ : Law β) (d : Survey S Γ a b m)
    (C : Finset ℕ) (j : S) (x : Bulk a b n m) (i y : ℕ) :
    (gather μ ρ F).pack.coeffAt d C j x i y =
      μ.integral fun z => (F z).pack.coeffAt d C j x i y := by
  rw [Packet.coeffAt]
  change (μ.prod ρ).integral _ = _
  rw [Law.prod_integral]
  refine congrArg μ.integral (funext fun z => ?_)
  rw [Packet.coeffAt]
  change _ = (F z).draw.integral _
  rw [he]
  rfl

lemma gather_mode (he : ∀ v, (F v).draw = ρ) (μ : Law β) (d : Survey S Γ a b m)
    (C G : Finset ℕ) (j : S) (x : Γ) (z : Bulk a b n m) (y : Γ) :
    (gather μ ρ F).pack.mode d C G j x z y =
      μ.integral fun i => (F i).pack.mode d C G j x z y := by
  rw [Packet.mode,gather_coeff he,Law.integral_mul_left]
  rfl

lemma gather_eta (he : ∀ v, (F v).draw = ρ) (μ : Law β) (d : Survey S Γ a b m)
    (C G : Finset ℕ) :
    (gather μ ρ F).pack.eta d C G = μ.integral fun i => (F i).pack.eta d C G := by
  simp only [Packet.eta,Law.integral_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold Packet.oneFreq
  rw [μ.integral_comm d.ν]
  refine congrArg d.ν.integral (funext fun x => ?_)
  rw [μ.integral_comm]
  refine congrArg (bulkDraws _ d.band).integral (funext fun z => ?_)
  rw [μ.integral_comm d.ν]
  exact congrArg d.ν.integral (funext fun y => gather_mode he μ d C G j x z y)

end Recipe

end
end Inverse47

-- RecipeBill
/-!
Recover the coefficient cost from the prime slots of the history. It suffices to know the products even when a sample fails the local tests.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C P G : Finset ℕ} {B R : ℝ}

namespace Recipe
variable {X Y : PrimeBox}

structure Account (X : PrimeBox) (F : Recipe S a b n m X.Ω) : Prop where
  law : F.draw = X.prior
  primes : ∀ h, pivots n (F.parts h) = X.values h
  scale : ∀ h, F.scale h ≤ X.total h

def primeBill (q : ℕ) (B : ℝ) := (1+((q+q:ℕ):ℝ)*B)^(q+q)

lemma Account.bill {F : Recipe S a b n m X.Ω} (h : Account X F)
    (hs : X.Sparse B) (hb : 0 ≤ B) : F.pack.bill ≤ primeBill X.count B := by
  change F.draw.avg (fun i => F.draw.avg (F.pack.ratio i)) ≤ _
  rw [h.law]
  refine (X.prior.avg_mono fun i => X.prior.avg_mono fun j => ?_).trans (hs.pair hb)
  simp only [Packet.ratio,Packet.two,pack,h.primes]
  exact div_le_div_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr (h.scale i))
    (Nat.cast_le.mpr (h.scale j)) (by positivity) (by positivity)) (by positivity)

lemma Account.gather {F : Y.Ω → Recipe S a b (n+1) m (X.Ω × X.Ω)}
    (hp : ∀ i h, pivots (n+1) ((F i).parts h) =
      Y.values i ∪ (X.values h.1 ∪ X.values h.2))
    (hs : ∀ i h, (F i).scale h ≤ Y.total i * (X.total h.1 * X.total h.2)) :
    Account (Y.add (X.add X)) (Recipe.gather Y.prior (X.prior.prod X.prior) F) := by
  refine ⟨rfl,?_,?_⟩
  · rintro ⟨i,h,k⟩
    rw [PrimeBox.values_add,PrimeBox.values_add]
    exact hp i (h,k)
  · rintro ⟨i,h,k⟩
    rw [PrimeBox.total_add,PrimeBox.total_add]
    exact hs i (h,k)

end Recipe

end
end Inverse47

-- RealMerge
/-!
A real extension of the switched weights by the explicit quotient. No integer test occurs inside this weight.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C P G : Finset ℕ} {B R : ℝ}

def restore (p : Pieces) (o j k : ℤ) (u v : ℕ) (x y : ℝ) : ℝ :=
  ((j:ℝ) * y * (massOf p.R * (v:ℝ)) - (k:ℝ) * x * (massOf p.L * (u:ℝ))) /
    ((o:ℝ)*massOf p.U)

namespace Recipe

def raisedAt (p : Pieces) (s : FrequencyTree S (n+1)) (z : Bulk a b (n+1) m) :=
  restore p s.1.val (frequencyRoot n s.2.1).val (frequencyRoot n s.2.2).val
    (Sweep.bulkNat (bulkL z)) (Sweep.bulkNat (bulkR z))

def merge (p : Pieces) (ψ : ℝ → ℝ) (F G : Recipe S a b n m α) :
    Recipe S a b (n+1) m (α × α) where
  draw := F.draw.prod G.draw
  parts h := (p,F.parts h.1,G.parts h.2)
  scale h := massOf p.U * (F.scale h.1 * G.scale h.2)
  test h s z x y :=
    if Disjoint p.L p.R then
      let q := raisedAt p s z x y
      (ψ q:ℂ) * (F.test h.1 s.2.1 (bulkL z) q x * conj (G.test h.2 s.2.2 (bulkR z) q y))
    else 0

lemma restore_cast {p : Pieces} {o j k q : ℤ} {u v x y : ℕ} (ho : o ≠ 0)
    (hu : 0 < massOf p.U)
    (he : j * (↑(y * massOf p.R * v:ℕ):ℤ) - k * (↑(x * massOf p.L * u:ℕ):ℤ) =
      o * (massOf p.U * q)) :
    restore p o j k u v x y = (q:ℝ) := by
  have hh := congrArg (fun z : ℤ => (z:ℝ)) he
  push_cast at hh
  rw [restore,div_eq_iff (by positivity)]
  linear_combination hh

end Recipe

end
end Inverse47

-- Pulse
/-!
A compact cutoff for the enlarged integer sums, extended to the real line. It is constant across the intended large-modulus cell.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C P G : Finset ℕ} {B R : ℝ}

def gate01 (u : ℝ) := max 0 (min 1 u)
def pulse (L : ℕ) (x : ℝ) := gate01 (min (16*(x/L)-1) (3-4*(x/L)))

lemma gate01_mem (u : ℝ) : 0 ≤ gate01 u ∧ gate01 u ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma gate01_diff (u v : ℝ) : |gate01 u - gate01 v| ≤ |u-v| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ le_rfl)
  simp

lemma gate01_support {u : ℝ} (h : gate01 u ≠ 0) : 0 < u := by
  by_contra! hn
  exact h (max_eq_left ((min_le_right _ _).trans hn))

lemma pulse_norm (L : ℕ) (x : ℝ) : ‖(pulse L x:ℂ)‖ ≤ 1 := by
  obtain ⟨hn,hu⟩ := gate01_mem (min (16*(x/L)-1) (3-4*(x/L)))
  rw [pulse,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn];exact hu

lemma pulse_diff (L : ℕ) (x y : ℝ) : |pulse L x - pulse L y| ≤ 16*|x-y|/L := by
  refine (gate01_diff _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_))
  · rw [sub_sub_sub_cancel_right,←mul_sub,←sub_div,abs_mul,abs_div,abs_of_nonneg (show (0:ℝ) ≤ L by positivity),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 16),mul_div_assoc]
  · rw [sub_sub_sub_cancel_left,←mul_sub,←sub_div,abs_mul,abs_div,abs_of_nonneg (show (0:ℝ) ≤ L by positivity),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_sub_comm y,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma pulse_support {L : ℕ} (hL : 0 < L) {x : ℝ} (hx : pulse L x ≠ 0) :
    0 < x ∧ x < L ∧ (L:ℝ) ≤ 16*x := by
  obtain ⟨hu,hv⟩ := lt_min_iff.mp (gate01_support hx)
  have hp : (0:ℝ) < L := by positivity
  have h₁ := (lt_div_iff₀ hp).mp (show (1:ℝ)/16 < x/L by linarith)
  have h₂ := (div_lt_iff₀ hp).mp (show x/(L:ℝ) < 3/4 by linarith)
  exact ⟨by linarith,by linarith,by linarith⟩

lemma pulse_full {L : ℕ} (hL : 0 < L) {x : ℝ} (h : L ≤ 8*x) (hx : 2*x ≤ L) :
    pulse L x = 1 := by
  have hp : (0:ℝ) < L := by positivity
  have hu : 1/8 ≤ x/L := (le_div_iff₀ hp).mpr (by linarith)
  have hv : x/L ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  rw [pulse,gate01,min_eq_left (le_min (by linarith) (by linarith)),max_eq_right zero_le_one]

structure Pulsed (d : Survey S Γ a b m) : Prop where
  pos : 0 < d.L
  eq : ∀ i : ℕ, d.ψ i = pulse d.L i

end
end Inverse47

-- ActualMerge
/-!
The explicit real-valued argument in a merge obeys the required parent switch identities.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s t' : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

variable {v w : E} {h k : α} {o : S}
    {F : E → E → Packet S a b (n+1) m (α × α)}

variable {W : I → E → Recipe S a b n m α}

def gluedFamily (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (W : I → E → Recipe S a b n m α) (l : I) (v w : E) :=
  Recipe.merge (Z.join l v w) (pulse d.L) (W l v) (W l w)

def gluedPack (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (W : I → E → Recipe S a b n m α) (l : I) (v w : E) :=
  (Z.gluedFamily d W l v w).pack

lemma restored_eq (Z : Sweep S a b n m α I E)
    (r r' : Item Γ a b n m S E) (hm : 0 < Z.mass l)
    (hs : frequencyRoot n s = r.2.1) (ht : frequencyRoot n t' = r'.2.1)
    {p : ℤ} (ho : o.val ≠ 0) (he : Z.rawDiff r r' = o.val * (Z.mass l*p)) :
    Recipe.raisedAt (Z.join l r.1 r'.1) (born o s t') (mergeBulk r.2.2.2 r'.2.2.2)
      r.2.2.1.val.size r'.2.2.1.val.size = (p:ℝ) := by
  simp only [Recipe.raisedAt,born,hs,ht,mergeL,mergeR]
  exact Recipe.restore_cast ho hm he

theorem make_glued (h : Pulsed d) (hm : 0 < Z.mass l) (hw : ∀ l v, Z.F l v = (W l v).pack)
    (hv : ∀ v w, (Z.gluedPack d W l v w).Sound d (Z.join l v w).parent
      (Z.newP l v w) (Z.newG l v w)) :
    Z.Glued d l (Z.gluedPack d W l) := by
  refine ⟨hm,?_,?_,?_,hv,?_,?_⟩
  · intro v w;rw [hw,hw];rfl
  · intro v w u k;rw [newTree,hw,hw];rfl
  · intro v w u k;rw [hw,hw];rfl
  · intro r r' o u k s t i _ hs ht hs'
    have he := Z.restored_eq r r' hm hs ht (d.freq.size _ o.property).1 hs'.2
    rw [Int.cast_natCast] at he
    simp only [raised,gluedPack,gluedFamily,Recipe.pack,Recipe.merge,he,hw,h.eq]
    rfl
  · intro r r' o u k s t p hs ht he hn
    have hx := Z.restored_eq r r' hm hs ht (d.freq.size _ o.property).1 he
    have hp : pulse d.L p ≠ 0 := by
      intro hz
      apply hn
      simp only [raised,gluedPack,gluedFamily,Recipe.pack,Recipe.merge,hx,hz,
        Complex.ofReal_zero,zero_mul,ite_self]
    obtain ⟨h₁,h₂,_⟩ := pulse_support h.pos hp
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

end Sweep

end
end Inverse47

-- SmoothWeight
/-!
Elementary modulus of continuity for the extended weights. Both large inputs are scaled by the common length of the integer window.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {Γ : Finset Giant} {a b n m : ℕ}
    {α β : Type} [Fintype α] [Fintype β]
    {d : Survey S Γ a b m} {C P G : Finset ℕ} {B R : ℝ}

variable {L : ℕ} {x x' y y' τ K J : ℝ}
    {u v : Bulk a b n m} {F : Recipe S a b n m α}

def Near (u v : Bulk a b n m) (τ : ℝ) :=
  ∀ i, |Real.log (u i).val - Real.log (v i).val| ≤ τ

structure Smooth (F : Recipe S a b n m α) (L : ℕ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  size : ∀ h s u x y, ‖F.test h s u x y‖ ≤ 1
  close : ∀ h s u v x x' y y' τ, 0 ≤ τ → Near u v τ →
    |x-x'| ≤ L*τ → |y-y'| ≤ L*τ →
    ‖F.test h s u x y - F.test h s v x' y'‖ ≤ K*τ

lemma prod_1 {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma norm_diff_prod {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a*b-c*d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*d + a*(b-d) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) hd
  · rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) ha

lemma norm_diff_three {a b c d e f : ℂ} (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hd : ‖d‖ ≤ 1) (hf : ‖f‖ ≤ 1) :
    ‖a*(c*conj e)-b*(d*conj f)‖ ≤ ‖a-b‖ + (‖c-d‖ + ‖e-f‖) := by
  have hf' : ‖conj f‖ ≤ 1 := by simpa only [RCLike.norm_conj] using hf
  refine (norm_diff_prod ha (prod_1 hd hf')).trans (add_le_add_right ?_ _)
  exact (norm_diff_prod hc hf').trans_eq (by rw [←map_sub,RCLike.norm_conj])

lemma pulse_close (hL : 0 < L) (hh : |x-y| ≤ L*τ) :
    ‖(pulse L x:ℂ)-pulse L y‖ ≤ 16*τ := by
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (pulse_diff L x y).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  nlinarith

lemma Near.refl (u : Bulk a b n m) (ht : 0 ≤ τ) : Near u u τ :=
  fun _ => by simpa using ht

lemma Near.symm (h : Near u v τ) : Near v u τ :=
  fun i => (abs_sub_comm _ _).trans_le (h i)

lemma Near.grow (h : Near u v τ) (ht : τ ≤ K) : Near u v K :=
  fun i => (h i).trans ht

end
end Inverse47

