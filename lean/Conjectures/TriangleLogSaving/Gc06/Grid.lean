import Conjectures.TriangleLogSaving.Gc06.Pattern

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

variable {k : ℕ} {s : Ix k → ℤ} {S b : ℤ} {N H r : ℕ}

def rootAt (S b : ℤ) (r x : ℕ) := (x:ℤ)+(S-b)*r
def high (S : ℤ) (H r : ℕ) := (H:ℤ)+S*r

theorem master (u : Layout s S b) (hn : 2000 ≤ N) (hh : chart (spanL S) N H r) :
    RangeData N (sm s r) (S*r) (high S H r) ∧ (high S H r+S*r) % 2 = 0 ∧
    (∀ x ∈ allF (sm s r), x % 5 = 0) ∧ (∀ x ∈ extra (sm s r), x % 5 = 0) := by
  obtain ⟨h,hs,hr,hsr,hH,hR⟩ := hh
  have up := u.pos
  have hp : (0:ℤ) < r := by omega
  have aux : (100:ℤ)*spanL S*r ≤ N := by exact_mod_cast hsr
  have big : (spanL S : ℤ) = 10*S := by simp [spanL,abs_of_pos up]
  rw [big,mul_assoc,mul_assoc] at aux
  have pos := mul_pos up hp
  have zn (G : Finset ℤ) (x : ℤ) (hx : x ∈ ampSet r G) : x % 5=0 := by
    obtain ⟨z,_,rfl⟩ := lin_eq.mp hx
    rw [Int.mul_emod,show (r:ℤ) % 5=0 by omega,mul_zero]
    rfl
  rw [lin_all,lin_extra]
  refine ⟨⟨hn,by unfold high; omega,by omega,enlarge u.unit hp,?_⟩,
    by unfold high; omega,zn _,zn _⟩
  rw [lin_extra,lin_all,lin_seed,← lin_union,← lin_union]
  intro z hz
  obtain ⟨z,hzz,rfl⟩ := lin_eq.mp hz
  rw [abs_mul,abs_of_pos hp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (u.small _ hzz) hp.le

def propRow (N : ℕ) (s : Ix k → ℤ) (S H : ℤ) (a : Bool) (O F : Finset ℤ) (x : ℤ) :=
    x % 5 = (if a then 4 else 1) ∧ ∀ j ∈ O, center N s S H (x+j) ∧
      ∀ d ∈ F, (x+j+d).toNat.Prime

theorem decode (u : Layout s S b) (hn : 2000 ≤ N) (hh : chart (spanL S) N H r)
    {O F : Finset ℤ} (p : Want s O F) {a : Bool} {x : ℕ}
    (hx : viable (spanL S) N H r a (needs s S b O F) (wants s b O)
      (weak s S b O F) (barr s S b O) x) :
    propRow N (sm s r) (S*r) (high S H r) a (ampSet r O) (ampSet r F) (rootAt S b r x) := by
  obtain ⟨lo,hi,h5,hp,hq,hj,ht⟩ := hx
  have g := (master u hn hh).1
  obtain ⟨_,_,hr,_,_,hR⟩ := hh
  have hsr := g.ss
  have hhm := g.hh
  have hh' : (v : ℤ) → v ∈ extra s ∪ (seed s ∪ allF s) → - (S*r) ≤ v*r ∧ v*r ≤ S*r := by
    intro v hv
    have hv' := u.small _ hv
    rw [abs_eq_max_neg] at hv'
    have hb : -S ≤ v ∧ v ≤ S := by omega
    have il := mul_le_mul_of_nonneg_right hb.1 (show (0:ℤ) ≤ r by omega)
    rw [neg_mul] at il
    exact ⟨il,mul_le_mul_of_nonneg_right hb.2 (by omega)⟩
  have hb := hh' _ (mem_union_right _ (mem_union_left _ u.base))
  have lo' : (H:ℤ)+9*spanL S*r ≤ 2*x := by exact_mod_cast lo
  rw [show (spanL S:ℤ) = 10*S by simp [spanL,abs_of_pos u.pos],mul_assoc 9, mul_assoc 10] at lo'
  constructor
  · unfold rootAt
    rw [Int.add_emod,Int.mul_emod,show (r:ℤ) % 5=0 by omega,mul_zero,Int.zero_emod, add_zero,Int.emod_emod,h5]
  intro z hz
  obtain ⟨j,hj',rfl⟩ := lin_eq.mp hz
  have hjs := hh' _ (mem_union_left _ (p.sub hj'))
  have rangeX : high S H r + 10*(S*r) ≤ 2*(rootAt S b r x + j*r) ∧
      100*(rootAt S b r x + j*r) ≤ 54*(N:ℤ) := by
    unfold high rootAt
    rw [sub_mul]
    omega
  have need (d) (hd : d ∈ ports s S ∪ F) :
      (rootAt S b r x + j*r + d*r).toNat.Prime := by
    have he := hp _ (mem_biUnion.mpr ⟨j,hj',mem_image.mpr ⟨d,hd,rfl⟩⟩)
    rwa [show rootAt S b r x + j*r + d*r = (x:ℤ)+(S-b+j+d)*r by unfold rootAt;ring]
  have goal (d) (hd : d ∈ ampSet r F) : (rootAt S b r x + j*r + d).toNat.Prime := by
    obtain ⟨d,hde,rfl⟩ := lin_eq.mp hd
    exact need _ (mem_union_right _ hde)
  refine ⟨⟨rangeX,?_,?_,?_⟩,goal⟩
  · rw [lin_seed]
    intro a ha
    obtain ⟨d,hd,rfl⟩ := lin_eq.mp ha
    have he := hq _ (mem_biUnion.mpr ⟨j,hj',mem_image.mpr ⟨d,hd,rfl⟩⟩)
    have hn' := hj _ (mem_biUnion.mpr ⟨j,hj',mem_union_left _ (mem_image.mpr ⟨d,hd,rfl⟩)⟩)
    rw [show high S H r - (rootAt S b r x + j*r+d*r) =
      (H:ℤ)-x+(b-j-d)*r by unfold high rootAt; ring,
      show high S H r+2*(S*r) - (rootAt S b r x+j*r+d*r) =
      (H:ℤ)-x+(b+2*S-j-d)*r by unfold high rootAt; ring]
    exact ⟨he,hn'⟩
  · rw [lin_ports]
    intro a ha
    obtain ⟨d,hd,rfl⟩ := lin_eq.mp ha
    exact need _ (mem_union_left _ hd)
  · rw [lin_all]
    intro a ha
    obtain ⟨d,hd,rfl⟩ := lin_eq.mp ha
    have hdn := hh' _ (mem_union_right _ (mem_union_right _ hd))
    constructor
    · have he := hj _ (mem_biUnion.mpr ⟨j,hj',mem_union_right _ (mem_image.mpr ⟨d,hd,rfl⟩)⟩)
      rwa [show high S H r+S*r-(rootAt S b r x+j*r+d*r) = (H:ℤ)-x+(b+S-j-d)*r by unfold high rootAt; ring]
    have en : 0 < (high S H r+S*r).toNat ∧ (high S H r+S*r).toNat ≤ 23*N := by omega
    by_cases h : d ∈ F
    · have he := need _ (mem_union_right _ h)
      rw [he.minFac_eq]
      have a : (5:ℝ) ≤ log ↑(high S H r + S*r).toNat := by
        have := Real.exp_one_lt_d9
        rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr en.1)]
        rw [show (5:ℝ)=5*1 by norm_num, ← Nat.cast_ofNat (n:=5), Real.exp_nat_mul]
        have h1 : exp 1 ≤ 3 := by linarith
        have h2 := pow_le_pow_left₀ (exp_pos 1).le h1 5
        exact h2.trans (by norm_num; exact_mod_cast (show 243 ≤ (high S H r+S*r).toNat by omega))
      have heq : (high S H r+S*r).toNat ≤ (rootAt S b r x+j*r+d*r).toNat^2 := by
        have hhg : 2 ≤ (rootAt S b r x+j*r+d*r).toNat := by omega
        have hl4 : 4 ≤ (rootAt S b r x+j*r+d*r).toNat := by omega
        nlinarith [show (high S H r+S*r).toNat ≤ 3*(rootAt S b r x+j*r+d*r).toNat by omega]
      have le := Real.log_le_log (Nat.cast_pos.mpr en.1) (show ((high S H r+S*r).toNat : ℝ) ≤
          ((rootAt S b r x+j*r+d*r).toNat:ℝ)^2 by exact_mod_cast heq)
      rw [Real.log_pow] at le
      have := Real.sq_sqrt (show 0 ≤ log ↑(high S H r+S*r).toNat by linarith)
      norm_num at le
      nlinarith
    have he := ht _ (mem_biUnion.mpr ⟨j,hj',mem_image.mpr ⟨d,mem_sdiff.mpr ⟨hd,h⟩,rfl⟩⟩)
    rw [show rootAt S b r x+j*r+d*r = (x:ℤ)+(S-b+j+d)*r by unfold rootAt;ring]
    exact lt_of_le_of_lt (Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.mpr en.1)
      (by exact_mod_cast en.2))) he
end TileC
