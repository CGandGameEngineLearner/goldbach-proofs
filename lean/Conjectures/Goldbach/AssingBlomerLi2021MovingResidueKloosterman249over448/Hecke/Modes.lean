import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Hecke.Uniformity
-- SPDX-License-Identifier: Apache-2.0

/-! ### AtomGrowth -/

/-! Closure of asymptotic upper bounds and commutation of the two rescalings. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


variable {f g : ℕ → ℝ} {R : ℝ}

lemma Growth.mono (h : Growth g R) (hle : ∀ n, f n ≤ g n) : Growth f R := by
  intro r hr
  obtain ⟨C,hC,hb⟩ := h r hr
  exact ⟨C,hC,fun i => (hle i).trans (hb _)⟩

lemma Growth.add (h : Growth f R) (h' : Growth g R) : Growth (fun j => f j + g j) R := by
  intro r hr
  obtain ⟨C,hC,hb⟩ := h r hr
  obtain ⟨D,hD,hd⟩ := h' r hr
  exact ⟨C+D,add_nonneg hC hD,fun i => by rw [add_mul];exact add_le_add (hb _) (hd _)⟩

lemma Growth.const (h : 1 ≤ R) (hz : 0 ≤ Z) : Growth (fun _ => Z) R :=
  fun _ hr => ⟨Z,hz,fun _ => le_mul_of_one_le_right hz (one_le_pow₀ (h.trans hr.le))⟩

lemma Growth.scale (h : Growth f R) (hz : 0 ≤ Z) : Growth (fun n => Z*f n) R := by
  intro r hr
  obtain ⟨C,hC,hb⟩ := h r hr
  exact ⟨Z*C,mul_nonneg hz hC,fun i => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb _) hz⟩

lemma Growth.sum {ι : Type*} {s : Finset ι} {F : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, Growth (F i) R) : Growth (fun j => ∑ i ∈ s, F i j) R := by
  intro r hr
  choose! C hC hb using fun i hi => h i hi r hr
  refine ⟨∑ i ∈ s, C i,sum_nonneg hC,fun n => ?_⟩
  rw [sum_mul]
  exact sum_le_sum fun i hi => hb i hi n

lemma grow_lower (D A : ℕ+) (a : Batch U i) (L : Level) :
    total (lower D (grow A a)) L = total (grow A (lower D a)) L := by
  refine total_congr _ L ?_ ?_
  · funext g
    rw [Batch.signal,Batch.signal]
    refine sum_congr rfl fun m _ => ?_
    have h : (lower D (grow A a)).F m = (grow A (lower D a)).F m := by
      funext y z
      simp only [WattProduct.Index.lower,grow,reduce,lengthen,smul_comm (root D) (root A)⁻¹]
    rw [h]
    rfl
  rw [reserve,reserve,area,size,size,area]
  change 30*(_/_)*a.power = 30*(_*_)*a.power
  rw [mul_div_assoc]

lemma grow_higher (D A : ℕ+) (a : Batch U i) (L : Level) :
    total (grow A (higher D a)) L = total (higher D (grow A a)) L := by
  refine total_congr _ L ?_ rfl
  funext g
  simp only [Batch.signal,grow,higher,mul_left_comm (A.val:ℤ) (D.val:ℤ)]

end MovingPlane.Hecke
end

/-! ### AtomLevel -/

/-! At a fixed prime any additional fixed multiplier can be absorbed by changing levels. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


open WattEnergy
variable {R : ℝ}

lemma fixed_factor (D : ℕ+) (a : Batch U i) (L : Level) :
    total (higher D a) L ≤ D.val*tau D.val *
      (3*reserve a + D.val * ∑ s ∈ choices D,
        weight D s * total (lower D a) (stage L s)) := by
  have hp : 1 ≤ D.val*tau D.val :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast D.pos) (tau_one D)
  have hh := raise_corr (packet L (higher D a) le_rfl) i D
  have h₀ := scale_gram (A:=D) a L le_rfl le_rfl
  have h₁ : 0 ≤ (D.val:ℝ)*tau D.val := zero_le_one.trans hp
  rw [total]
  refine (add_le_add hh (le_mul_of_one_le_left (reserve_nn _) hp)).trans ?_
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ h₁
  change gram (higher D a) (raise L D) U.cover + reserve a ≤ _
  refine (add_le_add_left h₀ (reserve a)).trans ?_
  rw [add_right_comm]
  exact add_le_add (le_of_eq (by unfold reserve; ring))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (gram_le _ _ le_rfl) (weight_nn D s)) (Nat.cast_nonneg _))

lemma fixed_gain (D A : ℕ+) (a : Batch U i) (L : Level) :
    gain (higher D a) L A ≤ D.val*tau D.val *
      (3*reserve a + D.val * ∑ s ∈ choices D,
        weight D s * gain (lower D a) (stage L s) A) := by
  rw [gain,div_le_iff₀' (Nat.cast_pos.mpr A.pos),grow_higher]
  refine (fixed_factor D (grow A a) L).trans_eq ?_
  simp_rw [grow_reserve,grow_lower,gain_def,mul_left_comm (weight D _) (A.val:ℝ),←mul_sum]
  ring

lemma fixed_growth {a : Batch U i} (D : ℕ+) (hr : 1 ≤ R)
    (h : ∀ L, Growth (trail (lower D a) L A) R) (L : Level) :
    Growth (trail (higher D a) L A) R := by
  have hh := Growth.sum (s:=choices D)
    (F:=fun s j => weight D s * trail (lower D a) (stage L s) A j)
    (fun s _ => (h _).scale (weight_nn D s))
  have ht := Growth.const hr (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (reserve_nn a))
  refine ((ht.add (hh.scale (Nat.cast_nonneg D.val))).scale
    (mul_nonneg (Nat.cast_nonneg D.val) (zero_le_one.trans (tau_one D)))).mono ?_
  exact fun n => fixed_gain D (A^n) a L

end MovingPlane.Hecke
end

/-! ### AtomPoint -/

/-! A finite line of modes is controlled by its individual diagonal norms. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


variable (a : Batch U i) {m : ℕ}

def pick (m : ℕ) : Batch U i :=
  {a with
    S := a.S.filter (· = m)
    inj := a.inj.mono (filter_subset ..)
    good := fun _ h => a.good _ (mem_filter.mp h).1}

lemma pick_signal (h : m ∈ a.S) : (pick a m).signal = a.term m := by
  funext g
  simp [Batch.signal,pick,filter_eq' _ m,h,Batch.term]

lemma pick_power (h : m ∈ a.S) : (pick a m).power = a.K m ^ 2 := by
  simp [Batch.power,pick,filter_eq' _ m,h]

lemma pick_corr (L : Level) :
    (flat L U.cover).corr i i a.signal a.signal =
      ∑ m ∈ a.S, (flat L U.cover).corr i i (pick a m).signal a.signal := by
  let E := flat L U.cover
  let f := fun g => conj (E.orbit i i a.signal g)
  have hf : Regular f := (E.regular_orbit i i a.regular).star
  change (∫ g, a.signal g * f g) = ∑ m ∈ a.S, ∫ g, (pick a m).signal g * f g
  rw [←integral_finsetSum _ fun m _ => ((packet L (pick a m) le_rfl).mul hf).int]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => ?_
  dsimp only
  rw [←sum_mul]
  exact congrArg (· * f g) (sum_congr rfl fun m hm => congrFun (pick_signal a hm).symm g)

lemma pick_gram (L : Level) : gram a L U.cover ≤ a.S.card * ∑ m ∈ a.S, total (pick a m) L := by
  let x := gram a L U.cover
  let f := fun m => Real.sqrt (total (pick a m) L)
  have hn : 0 ≤ x := gram_nn ..
  have he : x ≤ (∑ m ∈ a.S, f m) * Real.sqrt x := by
    rw [sum_mul]
    conv_lhs => unfold x gram; rw [pick_corr]
    refine (norm_sum_le ..).trans (sum_le_sum fun m hm => ?_)
    refine (Room.cauchy (packet L (pick a m) le_rfl) (packet L a le_rfl) i i).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (gram_le _ _ le_rfl)) (Real.sqrt_nonneg _)
  have hs := sq_sum_le_card_mul_sum_sq (s:=a.S) (f:=f)
  simp only [f,Real.sq_sqrt (total_nn ..)] at hs
  rcases hn.eq_or_lt with h|h
  · exact h.ge.trans (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => total_nn ..))
  refine le_trans ?_ hs
  apply le_of_mul_le_mul_right _ h
  have ht := pow_le_pow_left₀ h.le he 2
  rw [mul_pow,Real.sq_sqrt h.le,sq x] at ht
  exact ht

end MovingPlane.Hecke
end

/-! ### AtomBreak -/

/-! Growth of every individual mode suffices for the growth of the batch. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


variable {a : Batch U i} {R : ℝ}

lemma pick_gain (a : Batch U i) (L : Level) (A : ℕ+) :
    gain a L A ≤ reserve a + a.S.card * ∑ m ∈ a.S, gain (pick a m) L A := by
  rw [gain,div_le_iff₀' (Nat.cast_pos.mpr A.pos),total,grow_reserve,
    mul_add,add_comm]
  apply add_le_add le_rfl
  refine (pick_gram (grow A a) L).trans_eq ?_
  rw [mul_left_comm,mul_sum _ _ (A.val:ℝ)]
  exact congrArg ((a.S.card:ℝ) * ·) (sum_congr (s₁:=a.S) rfl fun m _ => gain_def A (pick a m) L)

lemma pick_growth (hr : 1 ≤ R) {L : Level}
    (h : ∀ m ∈ a.S, Growth (trail (pick a m) L A) R) :
    Growth (trail a L A) R := by
  have he := Growth.sum (s:=a.S) (F:=fun m => trail (pick a m) L A) h
  exact ((Growth.const hr (reserve_nn a)).add (he.scale (Nat.cast_nonneg a.S.card))).mono
    (fun _ => pick_gain _ _ _)

lemma unit_block : block 1 = {1} := by
  simp [block]

end MovingPlane.Hecke
end

/-! ### AtomSolo -/

/-! A length-one interval realizes precisely the shape of each individual Fourier mode. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


variable {δ : ℤ}

def soloLine (hd : δ ≠ 0) : Line := ⟨1,δ,1,one_pos,hd,le_rfl⟩

def solo (hd : δ ≠ 0) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) :=
  audio (soloLine hd) ⟨0,0⟩ t U h i

lemma solo_indices (hd : δ ≠ 0) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) :
    (solo hd t h i).S = {1} := unit_block

lemma solo_frequency (hd : δ ≠ 0) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) :
    (solo hd t h i).ν 1 = δ := by
  change δ*(1:ℕ)=_
  simp

lemma solo_power (hd : δ ≠ 0) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) :
    (solo hd t h i).power = 1 := by
  rw [solo,audio_power]
  change ((block 1).card:ℝ)=1
  simp [unit_block]

lemma solo_lower (hd : δ ≠ 0) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) (D : ℕ+) :
    lower D (solo hd t h i) = solo hd t (shrink_half D h) i := by
  let x : Twist := ⟨0,0⟩
  have he : (lower D (solo hd t h i)).F = (solo hd t (shrink_half D h) i).F := by
    funext m
    exact audio_reduce D (soloLine hd) (soloLine hd) x x t h i m m rfl
  have same_batch {V : Strip} {a b : Batch V i} (hs : a.S=b.S) (hn : a.ν=b.ν)
      (hf : a.F=b.F) (hk : a.K=b.K) : a=b := by
    cases a
    cases b
    congr
  exact same_batch rfl rfl he rfl

def isolate (l : Line) (x : Twist) (t : Tone) (m : ℕ) :=
  {t with w := l.tilt (x.bump t)*m}

lemma isolate_coeff (l : Line) (hd : δ ≠ 0) (x : Twist) (t : Tone) (i : Bool) (m : ℕ) :
    (soloLine hd).coeff ((Twist.mk 0 0).facing (isolate l x t m) i) 1 =
      l.coeff (x.facing t i) m := by
  rw [Line.coeff,Line.coeff]
  congr 1
  cases i <;> simp [Line.tilt,Twist.facing,Twist.bump,Twist.reverse,isolate,soloLine]
  ring

lemma isolate_amp (l : Line) (hd : δ ≠ 0) (x : Twist) (t : Tone) (h : 2*U.W ≤ U.P)
    (i : Bool) (m : ℕ) :
    (solo hd (isolate l x t m) h i).F 1 = (audio l x t U h i).F m := by
  funext y z
  unfold solo audio
  by_cases hy : y ∈ U.face i
  · rw [Line.amp _ _ _ _ _ _ _ _ hy,Line.amp _ _ _ _ _ _ _ _ hy,isolate_coeff]
    rfl
  rw [Line.outside _ _ _ _ _ _ _ _ hy,Line.outside _ _ _ _ _ _ _ _ hy]

end MovingPlane.Hecke
end

/-! ### AtomTransfer -/

/-! The positive and negative unit frequencies suffice for every signed interval. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


variable {m : ℕ} {δ : ℤ}

lemma isolated_signal (l : Line) (x : Twist) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool)
    (hm : m ∈ block l.M) (hd : δ ≠ 0) (he : (D.val:ℤ)*δ=l.σ*m) (A : ℕ+) :
    (grow A (pick (audio l x t U h i) m)).signal =
      (grow A (higher D (solo hd (isolate l x t m) h i))).signal := by
  let b := solo hd (isolate l x t m) h i
  let a := audio l x t U h i
  have hs : (grow A (higher D b)).S = {1} := solo_indices hd (isolate l x t m) h i 
  have hm' : m ∈ a.S := hm
  change (pick (grow A a) m).signal = (grow A (higher D b)).signal
  funext g
  rw [pick_signal (grow A a) hm',Batch.signal,hs,sum_singleton]
  have hν : (D.val:ℤ)*b.ν 1=a.ν m := by unfold b; rw [solo_frequency];exact he
  have hF : b.F 1 = a.F m := isolate_amp l hd x t h i m
  simp only [Batch.term,grow,higher,hν,hF]

lemma isolated_trail (l : Line) (x : Twist) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool)
    (hm : m ∈ block l.M) (hd : δ ≠ 0) (he : (D.val:ℤ)*δ=l.σ*m) (A : ℕ+) (L : Level) :
    trail (pick (audio l x t U h i) m) L A =
      trail (higher D (solo hd (isolate l x t m) h i)) L A := by
  funext j
  rw [trail,trail,gain,gain]
  refine congrArg (· / ((A^j).val:ℝ))
    (total_congr _ L (isolated_signal l x t h i hm hd he _) ?_)
  rw [grow_reserve,grow_reserve,reserve,reserve,pick_power _ hm]
  have hn : (audio l x t U h i).K m = 1 := (mul_one _).trans (l.coeff_norm x m)
  have hh : (higher D (solo hd (isolate l x t m) h i)).power=1 := solo_power hd (isolate l x t m) h i
  rw [hn,one_pow,hh]

def Solos (α : ℝ) :=
  ∀ (A : ℕ+), A.val.Prime → ∀ (δ : ℤ) (hd : δ ≠ 0), δ.natAbs = 1 →
    ∀ (t : Tone) (U : Strip) (h : 2*U.W ≤ U.P) (i : Bool) (L : Level),
      Growth (trail (solo hd t h i) L A) ((A.val:ℝ)^α)

theorem Solos.law (hα : 0 ≤ α) (hs : Solos α) : Law α := by
  intro A hp l _ x t U h i L _
  have hr : 1 ≤ (A.val:ℝ)^α := Real.one_le_rpow (by exact_mod_cast A.pos) hα
  refine pick_growth hr (fun m hm => ?_)
  have hm' : m ∈ block l.M := hm
  let D : ℕ+ := ⟨l.A*m,Nat.mul_pos l.ap (mem_block.mp hm').1⟩
  have hn : l.σ.sign ≠ 0 := by simp [l.nz]
  have he : (D.val:ℤ)*l.σ.sign = l.σ*m := by
    change ((l.σ.natAbs*m:ℕ):ℤ)*_ = _
    rw [Int.natCast_mul,mul_comm _ l.σ.sign,←mul_assoc,Int.sign_mul_natAbs]
  rw [isolated_trail l x t h i hm' hn he]
  apply fixed_growth D hr
  intro H
  rw [solo_lower]
  exact hs A hp _ hn (show l.σ.sign.natAbs = 1 by
    rcases lt_or_gt_of_ne l.nz with h|h
    · simp [Int.sign_eq_neg_one_of_neg h]
    simp [Int.sign_eq_one_of_pos h]) _ _ _ _ H

end MovingPlane.Hecke
end

/-! ### AtomSigns -/

/-! Conjugating the complete frame removes the negative frequency. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


def conjugate (t : Tone) : Tone := ⟨-t.x,-t.y,-t.z,-t.w⟩

lemma conjugate_form (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) (y : Row) (z : ℝ) :
    (solo (neg_ne_zero.mpr one_ne_zero) t h i).F 1 y z =
      conj ((solo one_ne_zero (conjugate t) h i).F 1 y z) := by
  unfold solo audio
  by_cases hy : y ∈ U.face i
  · rw [Line.amp _ _ _ _ _ _ _ _ hy,Line.amp _ _ _ _ _ _ _ _ hy]
    cases i <;> simp [Line.twistRow,Tone.base,wide,thin,Line.edge,Line.coeff,Line.tilt,
      Twist.facing,Twist.bump,Twist.reverse,soloLine,conjugate,osc_conj]
    all_goals ring_nf
    all_goals simp
  rw [Line.outside _ _ _ _ _ _ _ _ hy,Line.outside _ _ _ _ _ _ _ _ hy,map_zero]

lemma solo_grow_signal {δ : ℤ} (hd : δ ≠ 0) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool)
    (D : ℕ+) (g : Chart) :
    (grow D (solo hd t h i)).signal g =
      mode i (D.val*δ) (lengthen D ((solo hd t h i).F 1)) g := by
  simp only [Batch.signal,grow,solo_indices,sum_singleton,solo_frequency]

lemma conjugate_signal (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) (D : ℕ+) (g : Chart) :
    (grow D (solo (neg_ne_zero.mpr one_ne_zero) t h i)).signal g =
      conj ((grow D (solo one_ne_zero (conjugate t) h i)).signal g) := by
  rw [solo_grow_signal,solo_grow_signal]
  unfold mode lengthen
  split
  · simp [conjugate_form,osc_conj]
  simp

lemma conjugate_gram {a b : Batch U i} (hc : ∀ g, a.signal g = conj (b.signal g)) (L : Level) :
    gram a L U.cover = gram b L U.cover := by
  have he : (flat L U.cover).corr i i a.signal a.signal =
      conj ((flat L U.cover).corr i i b.signal b.signal) := by
    simp only [Room.corr,Room.orbit,hc,←integral_conj,map_mul,map_sum]
  rw [gram,gram,he,RCLike.norm_conj]

lemma conjugate_trail (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) (L : Level) (A : ℕ+) :
    trail (solo (neg_ne_zero.mpr one_ne_zero) t h i) L A =
      trail (solo one_ne_zero (conjugate t) h i) L A := by
  funext j
  rw [trail,trail,gain,gain,total,total,conjugate_gram (conjugate_signal t h i _),
    grow_reserve,grow_reserve,reserve,reserve,solo_power,solo_power]

end MovingPlane.Hecke
end

/-! ### AtomPhase -/

/-! Phases depending only on the determinant cancel in every diagonal contribution. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


def basicTone (u v : ℝ) : Tone := ⟨u,v,0,0⟩
def discTone (t : Tone) (i : Bool) (z : ℝ) :=
  if i then -(t.z*z+t.w) else t.z*z+t.w

lemma basic_form (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) (y : Row) (z : ℝ) :
    (solo one_ne_zero t h i).F 1 y z =
      osc (discTone t i z) * (solo one_ne_zero (basicTone t.x t.y) h i).F 1 y z := by
  unfold solo audio
  by_cases hy : y ∈ U.face i
  · rw [Line.amp _ _ _ _ _ _ _ _ hy,Line.amp _ _ _ _ _ _ _ _ hy]
    cases i <;> simp [Line.twistRow,Tone.base,wide,thin,Line.edge,Line.coeff,Line.tilt,
      Twist.facing,Twist.bump,Twist.reverse,soloLine,basicTone,discTone,
      osc_add,osc_zero] <;> ring
  rw [Line.outside _ _ _ _ _ _ _ _ hy,Line.outside _ _ _ _ _ _ _ _ hy,mul_zero]

lemma basic_signal (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) (D : ℕ+) (g : Chart) :
    (grow D (solo one_ne_zero t h i)).signal g =
      osc (discTone t i (disc g)) *
        (grow D (solo one_ne_zero (basicTone t.x t.y) h i)).signal g := by
  rw [solo_grow_signal,solo_grow_signal]
  unfold mode lengthen
  split
  · rw [basic_form t,mul_assoc]
  rw [mul_zero]

lemma disc_gram {a b : Batch U i} {f : ℝ → ℝ}
    (hc : ∀ g, a.signal g = osc (f (disc g)) * b.signal g) (L : Level) :
    gram a L U.cover = gram b L U.cover := by
  rw [gram,gram,Room.corr_eq (packet L a le_rfl) a.regular,
    Room.corr_eq (packet L b le_rfl) b.regular]
  apply congrArg norm
  refine sum_congr rfl fun p _ => integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  rw [hc,hc,Motion.disc_move,map_mul,mul_mul_mul_comm,Complex.mul_conj',
    osc_norm,Complex.ofReal_one,one_pow,one_mul]

lemma basic_trail (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) (L : Level) (A : ℕ+) :
    trail (solo one_ne_zero t h i) L A =
      trail (solo one_ne_zero (basicTone t.x t.y) h i) L A := by
  funext j
  rw [trail,trail,gain,gain,total,total,disc_gram (basic_signal t h i _),
    grow_reserve,grow_reserve,reserve,reserve,solo_power,solo_power]

end MovingPlane.Hecke
end

/-! ### AtomPolynomial -/

/-! Uniformization at the unramified levels gives the growth bound at every fixed level. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


variable {R : ℝ} {a : Batch U i}

lemma poly_bound {r : ℝ} (hr : 1 < r) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n:ℝ)+1)^k ≤ C * r^n := by
  obtain ⟨K,hK⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k hr).bddAbove_range
  have hp := one_pos.trans hr
  refine ⟨max K 0 * r,by positivity,fun n => ?_⟩
  have h := hK (Set.mem_range_self (f:=fun n : ℕ => (n:ℝ)^k/r^n) (n+1))
  have he := (div_le_iff₀ (pow_pos hp (n+1))).mp (h.trans (le_max_left K 0))
  simpa only [Nat.cast_succ,pow_succ',mul_assoc] using he

lemma polynomial_growth (hr : 0 < R) {f : ℕ → ℝ} (k : ℕ) (hz : 0 ≤ Z)
    (h : ∀ j, f j ≤ Z*((j:ℝ)+1)^k*R^j) : Growth f R := by
  intro r hs
  obtain ⟨C,hC,hb⟩ := poly_bound ((one_lt_div hr).mpr hs) k
  refine ⟨Z*C,mul_nonneg hz hC,fun j => ?_⟩
  refine (h _).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb _) hz) (pow_nonneg hr.le _)).trans_eq ?_)
  rw [mul_assoc Z, mul_assoc Z, mul_assoc C,←mul_pow,div_mul_cancel₀ _ hr.ne']

lemma basis_ceiling (a : Batch U i) (A K V : ℕ+) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ F W : ℕ+, V=F*W → basisCost a A K W ≤ T := by
  let c (u : ℕ) := due a A K u
  refine ⟨∑ u ∈ V.val.divisors, c u,sum_nonneg (fun u _ => due_nn ..),?_⟩
  intro F W he
  have hW : W.val ∈ V.val.divisors := Nat.mem_divisors.mpr
    ⟨by rw [he,PNat.mul_coe];exact dvd_mul_left ..,V.pos.ne'⟩
  have hh := single_le_sum (f:=c) (fun u _ => due_nn ..) hW
  simpa only [c,due,station_val,basisCost] using hh

lemma full_station (hp : Nat.Prime A.val) (hα : 0 ≤ α) (hi : Input a A α) (K V : ℕ+) :
    Growth (trail a (station K V) A) ((A.val:ℝ)^α) := by
  obtain ⟨T,hT,hh⟩ := basis_ceiling a A K V
  have ha := (Nat.cast_pos (α:=ℝ)).mpr A.pos
  refine polynomial_growth (by positivity) 4 (by positivity : 0 ≤ 192*K.val*T) (fun j => ?_)
  obtain ⟨F,W,hf,_,he⟩ := select_price hp hα hi K V j
  have hk : factor K (A^j) ≤ K.val := Nat.cast_le.mpr (Nat.gcd_le_left _ K.pos)
  have hh' := height_one A hα j
  have h₀ := factor_one K (A^j)
  refine he.trans ?_
  have h₁ : height A α j = ((A.val:ℝ)^α)^j := by
    rw [height,PNat.pow_coe,Nat.cast_pow,←Real.rpow_natCast_mul ha.le,mul_comm,Real.rpow_mul_natCast ha.le]
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hk (zero_le_one.trans hh')) (hh F W hf)
    (basis_nn ..) (by positivity)
  rw [mul_assoc (192*_),h₁] at *
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_
  ring

end MovingPlane.Hecke
end

/-! ### AtomStation -/

/-! The unramified bound is needed just for levels with the diagonal entries prescribed modulo the full level. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


variable {R : ℝ} {a : Batch U i} {L H : Level}

lemma same_gain (h : L.straight = H.straight) (a : Batch U i) (D : ℕ+) :
    gain a L D = gain a H D := by
  have he (B : ℝ) : (flat L B).active i i = (flat H B).active i i := by
    ext p
    rw [Room.mem_active,Room.mem_active]
    change (p ∈ L.straight ∧ _) ↔ (p ∈ H.straight ∧ _)
    rw [h]
    rfl
  simp only [gain,total,gram,Room.corr,Room.orbit,he]

lemma station_exists (L : Level) :
    ∃ K V : ℕ+, L.q = K.val*V.val ∧ L.straight = (station K V).straight := by
  obtain ⟨v,hv⟩ := dvd_trans L.div (show L.r ∣ L.q from dvd_mul_right ..)
  have hv' : 0 < v := Nat.pos_of_ne_zero fun h => L.qp.ne' (hv.trans (by rw [h,mul_zero]))
  refine ⟨⟨L.k,L.kp⟩,⟨v,hv'⟩,hv,?_⟩
  rw [Level.straight,Level.straight,hv]
  rfl

lemma narrow_gain (a : Batch U i) (D K V : ℕ+) :
    gain a (station K V) D ≤ V.val * gain a (station (V*K) 1) D := by
  have he : (station K V).straight = (raise (station K 1) V).straight := by
    simp only [Level.straight,Level.q,station,raise,PNat.one_coe,one_mul]
    rfl
  rw [same_gain he,gain,gain,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [total,total,mul_add]
  exact add_le_add (comparison (narrow_rank V K 1)
    (packet _ (grow D a) le_rfl) i) (le_mul_of_one_le_left (reserve_nn _) (by exact_mod_cast V.pos))

def TopInput (a : Batch U i) (A : ℕ+) (α : ℝ) :=
  ∀ K : ℕ+, A.val.Coprime K.val →
    Growth (trail a (station K 1) A) ((A.val:ℝ)^α)

theorem TopInput.input (h : TopInput a A α) : Input a A α := by
  intro L hp
  obtain ⟨K,V,hq,he⟩ := station_exists L
  rw [hq,mul_comm] at hp
  refine ((h (V*K) hp).scale (Nat.cast_nonneg V.val)).mono ?_
  intro j
  rw [trail,same_gain he]
  exact narrow_gain a _ _ _

theorem TopInput.all (h : TopInput a A α) (hp : Nat.Prime A.val) (hα : 0 ≤ α) (L : Level) :
    Growth (trail a L A) ((A.val:ℝ)^α) := by
  obtain ⟨K,V,_,he⟩ := station_exists L
  have hh : trail a L A = trail a (station K V) A := funext fun j => same_gain he a _
  rw [hh]
  exact full_station hp hα h.input K V

end MovingPlane.Hecke
end

/-! ### AtomSingle -/

/-! Only the unramified positive unit-frequency atom with two real Fourier variables is required. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


def Single (α : ℝ) :=
  ∀ (A : ℕ+), A.val.Prime → ∀ (u v : ℝ) (U : Strip) (h : 2*U.W ≤ U.P) (i : Bool),
    TopInput (solo one_ne_zero (basicTone u v) h i) A α

lemma Single.solos (hα : 0 ≤ α) (hs : Single α) : Solos α := by
  intro A hp δ hd hd' t U h i L
  have hh (t : Tone) : Growth (trail (solo one_ne_zero t h i) L A) ((A.val:ℝ)^α) := by
    rw [basic_trail]
    exact (hs A hp _ _ U h i).all hp hα L
  rcases Int.natAbs_eq_iff.mp hd' with hδ|hδ
  · norm_num at hδ
    subst δ
    exact hh t
  norm_num at hδ
  subst δ
  rw [conjugate_trail]
  exact hh _

lemma Law.single (h : Law α) : Single α := by
  intro A hp u v U hu i K hk
  have he := h A hp (soloLine one_ne_zero) (show A.val.Coprime (Int.natAbs 1) by simp)
    ⟨0,0⟩ (basicTone u v) U hu i (station K 1)
  exact he (by simpa only [station,Level.q,PNat.one_coe,mul_one] using hk)

theorem single_iff (hα : 0 ≤ α) : Single α ↔ Law α :=
  ⟨fun hs => (hs.solos hα).law hα,Law.single⟩

theorem unconditional_single : Single (1/2) := weil_law.single

end MovingPlane.Hecke
end
