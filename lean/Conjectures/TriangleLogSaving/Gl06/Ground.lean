import Conjectures.TriangleLogSaving.Gl06.Setup
import Conjectures.TriangleLogSaving.Gl06.Sample

open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace SpanG
open Crown

theorem space {N : ℕ} {v : V} (h : RangeData N v) (k : K) :
    test k v ∈ Set.Icc (8*(N:ℤ)) (15*N) := by
  have ds := h.ds
  have ex : 0 ≤ extra v k.1 ∧ extra v k.1 ≤ S v := by
    generalize k.1 = j
    fin_cases j <;> simp [extra,diff] <;> omega
  have tg : -S v ≤ tag v k.2 ∧ tag v k.2 ≤ S v := by
    generalize k.2 = j
    fin_cases j <;> simp [tag] <;> omega
  have hh := h.hh
  have ss := h.ss
  have xx := h.xx (groupOf k.1)
  rw [Set.mem_Icc,test,row]
  split <;> omega

private theorem sampleRange {T : ℕ} (ht : 1 ≤ T) (v : V)
    (b : ∀ i, |v i - model T i| ≤ 500*(T:ℤ)) : RangeData (scale*T) v := by
  have bh : |H v - (20*(100000000000*(T:ℤ))+6)| ≤ 500*T := by
    simpa [H,model,scale,mul_assoc] using b 0
  have bs : |S v - (1000000000*(T:ℤ)+6)| ≤ 500*T := by
    simpa [S,model] using b 1
  rw [abs_le] at bh bs
  have bx (i : Fin 6) :
      |X v i - (1100000000000*(T:ℤ)+i.val*(5000000000*(T:ℤ)))| ≤ 1000*T := by
    have hx := b ⟨i.val+6, by omega⟩
    fin_cases i <;> simp [X,model,scale,abs_le] at hx ⊢ <;> omega
  unfold scale
  constructor
  · omega
  · push_cast; omega
  · push_cast; omega
  · have h0 := b 2
    have h1 := b 3
    have h2 := b 4
    have h3 := b 5
    simp [D,model,abs_le] at h0 h1 h2 h3 ⊢
    omega
  · intro i
    have h := abs_le.mp (bx i)
    have hm := mul_le_mul_of_nonneg_right
      (show (i.val:ℤ) ≤ 5 by omega) (show (0:ℤ) ≤ 5000000000*T by positivity)
    have hn : (0:ℤ) ≤ i.val*(5000000000*(T:ℤ)) := by positivity
    push_cast
    omega
  · intro i j hij
    have hi := abs_le.mp (bx i)
    have hj := abs_le.mp (bx j)
    have hm := mul_le_mul_of_nonneg_right
      (show (i.val:ℤ)+1 ≤ j.val by omega) (show (0:ℤ) ≤ 5000000000*T by positivity)
    rw [add_mul,one_mul] at hm
    omega

theorem place {T M : ℕ} (ht : 1 ≤ T) {z : Var → ℕ} :
    z ∈ grid Var T M → RangeData (scale*T) (sample (model T) z) := by
  have h := @bounds T M (model T) z
  generalize (z ∈ grid Var T M) = P at h ⊢
  intro hp
  exact sampleRange ht (sample (model T) z) fun i => (h hp i).1


private theorem wheelSmall {p : ℕ} (hp : p.Prime) (hw : p ∣ wheel) : p ≤ 300 := by
  have hh : wheel.primeFactors = (300:ℕ).primesLE :=
    Nat.primeFactors_prod fun p h => Nat.prime_of_mem_primesLE h
  have hw0 : 0 < wheel :=
    prod_pos fun p h => (Nat.prime_of_mem_primesLE h).pos
  have h := Nat.mem_primeFactors.mpr ⟨hp,hw,hw0.ne'⟩
  rw [hh] at h
  exact Nat.le_of_mem_primesLE h

private theorem wheelD {p : ℕ} (hp : p.Prime) (h : p ≤ 300) : (p:ℤ) ∣ (wheel:ℤ) := by
  exact_mod_cast (show p ∣ wheel from dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨h,hp⟩))

private theorem residues {W : ℤ} {T : ℕ} (ht : W ∣ T) {v : V}
    (b : ∀ i, W ∣ v i - model T i) :
    H v ≡ 6 [ZMOD W] ∧ S v ≡ 6 [ZMOD W] ∧ (∀ i, D v i ≡ 0 [ZMOD W]) ∧
    ∀ j, row v j ≡ (if j = 1 then 353 else 373) [ZMOD W] := by
  have h (i : Fin 12) : v i ≡ model 0 i [ZMOD W] := by
    refine (Int.modEq_iff_dvd.mpr (b i)).symm.trans ?_
    symm
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨k,hk⟩ := ht
    fin_cases i <;> simp [model,hk,scale] <;> ring_nf <;>
      repeat' first | apply dvd_mul_of_dvd_left | exact dvd_refl _
  have d (i : Fin 4) : D v i ≡ 0 [ZMOD W] := by
    unfold D
    refine (h _).trans ?_
    fin_cases i <;> simp [model]
  refine ⟨(h 0).trans (by simp [model]),(h 1).trans (by simp [model]),d,?_⟩
  intro j
  have ex : extra v j ≡ 0 [ZMOD W] := by
    have d01 := (d 0).add (d 1)
    have d02 := (d 0).add (d 2)
    have d12 := (d 1).add (d 2)
    have d3 := (d 3).mul_left 2
    simp only [add_zero,mul_zero] at d01 d02 d12 d3
    fin_cases j <;> simp [extra,diff,d01,d02,d12,d3]
  have hx : X v (groupOf j) ≡ (if j = 1 then 353 else 373) [ZMOD W] := by
    unfold X
    refine (h _).trans ?_
    fin_cases j <;> simp [groupOf,model]
  have hu := hx.add ex
  rw [add_zero] at hu
  exact hu


private theorem excludeSmall {p : ℕ} (hp : p.Prime) (hl : p ≤ 300) (t : ℤ)
    (ht : t = -347 ∨ t = -367 ∨ t = 353 ∨ t = 373 ∨ t = 359 ∨ t = 379 ∨ t = 347 ∨ t = 367) :
    ¬(p:ℤ) ∣ t := by
  have h : t.natAbs.Prime ∧ 300 < t.natAbs := by
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  intro hd
  have e := (Nat.prime_dvd_prime_iff_eq hp h.1).mp
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
  omega

private theorem tested {W : ℤ} {v : V} (h : H v ≡ 6 [ZMOD W]) (s : S v ≡ 6 [ZMOD W])
    (d : ∀ i, D v i ≡ 0 [ZMOD W])
    (r : ∀ j, row v j ≡ (if j = 1 then 353 else 373) [ZMOD W])
    (j : K) (p : ℕ) (hp : p.Prime) (hl : p ≤ 300) (hw : (p:ℤ) ∣ W) :
    ¬(p:ℤ) ∣ test j v := by
  have tg : tag v j.2 ≡ 6 [ZMOD W] ∨ tag v j.2 ≡ -6 [ZMOD W] ∨ tag v j.2 ≡ 0 [ZMOD W] := by
    have dn (i : Fin 4) : -D v i ≡ 0 [ZMOD W] := by simpa using (d i).neg
    generalize j.2 = i
    fin_cases i <;> simp [tag,s,s.neg,d,dn]
  have hr := r j.1
  unfold test
  split
  · rw [((h.sub hr).of_dvd hw).dvd_iff]
    apply excludeSmall hp hl
    split <;> norm_num
  · rcases tg with t|t|t <;> rw [((hr.add t).of_dvd hw).dvd_iff] <;>
      apply excludeSmall hp hl <;> split <;> norm_num


private theorem side {W : ℤ} {v : V} (h : H v ≡ 6 [ZMOD W]) (s : S v ≡ 6 [ZMOD W])
    (d : ∀ i, D v i ≡ 0 [ZMOD W])
    (r : ∀ j, row v j ≡ (if j = 1 then 353 else 373) [ZMOD W])
    (hd : ∀ p : ℕ, p.Prime → p ≤ 300 → (p:ℤ) ∣ W) :
    (H v + S v) % 2 = 0 ∧ (∀ i, D v i % 3 = 0) ∧
    ∀ j : Fin 10, (row v j % 3 = if j = 1 then 2 else 1) ∧
      (5:ℤ) ∣ H v + 2*S v - row v j ∧
      (∀ d ∈ arms v, (11:ℤ) ∣ H v + S v - (row v j+d) ∨ (19:ℤ) ∣ H v + S v - (row v j+d)) := by
  have h2 : 2 ∣ W := hd 2 (by norm_num) (by norm_num)
  have h3 : 3 ∣ W := hd 3 (by norm_num) (by norm_num)
  have h5 : 5 ∣ W := hd 5 (by norm_num) (by norm_num)
  have h11 : 11 ∣ W := hd 11 (by norm_num) (by norm_num)
  have h19 : 19 ∣ W := hd 19 (by norm_num) (by norm_num)
  refine ⟨(h.add s).of_dvd h2, fun i => (d i).of_dvd h3, ?_⟩
  intro j
  refine ⟨?_,?_,?_⟩
  · have hr := (r j).of_dvd h3
    unfold Int.ModEq at hr
    rw [hr]
    split <;> norm_num
  · rw [(((h.add (s.mul_left 2)).sub (r j)).of_dvd h5).dvd_iff]
    split <;> norm_num
  · intro a ha
    have he : a ≡ 0 [ZMOD W] := by
      rcases mem_union.mp ha with h|h <;> obtain ⟨i,_,rfl⟩ := mem_image.mp h
      · exact d i
      · simpa using (d i).neg
    have hu := (h.add s).sub ((r j).add he)
    rw [(hu.of_dvd h11).dvd_iff,(hu.of_dvd h19).dvd_iff]
    split <;> norm_num

theorem initial {T : ℕ} (ht : 1 ≤ T) (hw : wheel ∣ T) {z : Var → ℕ} :
    z ∈ grid Var T wheel →
    let v := sample (model T) z
    (∀ j : K, ∀ p : ℕ, p.Prime → p ∣ wheel → ¬(p:ℤ) ∣ test j v) ∧
    (H v + S v) % 2 = 0 ∧ (∀ i, D v i % 3 = 0) ∧
    ∀ j : Fin 10, (row v j % 3 = if j = 1 then 2 else 1) ∧
      (5:ℤ) ∣ H v + 2*S v - row v j ∧
      (∀ d ∈ arms v, (11:ℤ) ∣ H v + S v - (row v j+d) ∨ (19:ℤ) ∣ H v + S v - (row v j+d)) := by
  have _ := ht
  have hb := @bounds T wheel (model T) z
  generalize (z ∈ grid Var T wheel) = P at hb ⊢
  intro hp v
  obtain ⟨h,s,d,r⟩ := residues (Int.natCast_dvd_natCast.mpr hw)
    (v := v) (fun i => (hb hp i).2)
  exact ⟨fun j p pp hw' => tested h s d r j p pp (wheelSmall pp hw')
    (Int.natCast_dvd_natCast.mpr hw'), side h s d r (fun _ => wheelD)⟩

end SpanG
