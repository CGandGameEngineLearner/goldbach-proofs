import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U31
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger032 for the common LinnikFiveUnconditional environment.

/- InletRinse -/
section
namespace Linnik2.Inlet
open Finset Real Filter Function Wheel Sieve Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h t q l H p W : ℕ} {f g z v : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ}
open Sieve.Shell (exponent)
open Pier GridCS Model Skew.Band.Mean Mast Marina Spectral
variable {P₀ : Setting} {Y : Stream} {U : Set (ZMod X → ℝ)}

def stroke (d h : ℕ) (g : ZMod X → ℝ) :=
  g-shift (ray X d h) (shift (-ray X d h) g)

def sweep (d : ℕ) : List ℕ → (ZMod X → ℝ) → (ZMod X → ℝ)
  | [], g => g
  | h :: hs,g => stroke d h (sweep d hs g)

variable [NeZero X] [NeZero (span d X)]

omit [NeZero (span d X)] in
lemma Near.sub (h₁ : Near U g ε) (h₂ : Near U f η) : Near U (g-f) (ε+η) := by
  intro v hv
  rw [pair_sub]
  exact (abs_sub _ _).trans (add_le_add (h₁ v hv) (h₂ v hv))

lemma Near.stroke (hu : Stable U)
    (h₁ : Near U (z-g) ε) (h₂ : Near U (shift (-ray X d h) z) ε) :
    Near U (z-Inlet.stroke d h g) (3*ε) := by
  let a := ray X d h
  have h₃ := ((h₁.drift hu (-a)).sub h₂).drift hu a
  have he := h₁.sub h₃
  simp only [map_sub] at he
  rw [show 3*ε = ε+(ε+ε) by ring]
  convert he using 1
  unfold Inlet.stroke a
  abel

lemma Near.sweep (hu : Stable U) (h₁ : Near U (z-g) ε) (he : 0 ≤ ε)
    (hs : List ℕ) (h₂ : ∀ h ∈ hs, Near U (shift (-ray X d h) z) ε) :
    Near U (z-Inlet.sweep d hs g) (3^hs.length*ε) := by
  induction hs with
  | nil => simpa [Inlet.sweep] using h₁
  | cons h hs ih =>
    rw [Inlet.sweep,List.length_cons,pow_succ',mul_assoc]
    apply Near.stroke hu (ih (fun h hh => h₂ h (List.mem_cons_of_mem _ hh)))
    exact fun v hv => (h₂ h (List.mem_cons_self ..) v hv).trans
      (le_mul_of_one_le_left he (one_le_pow₀ (by norm_num)))


end
end Linnik2.Inlet

end

/- InletModes -/
section
namespace Linnik2.Inlet
open Finset Real Filter Function Wheel Sieve Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h t q l H p W : ℕ} {f g z v : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ}
open Sieve.Shell (exponent)
open Pier GridCS Model Skew.Band.Mean Mast Marina Spectral
variable {P₀ : Setting} {Y : Stream} {U : Set (ZMod X → ℝ)}

def Quiet [NeZero X] (d H : ℕ) (δ : ℝ) (ξ : ZMod X) :=
  ∀ h ∈ Icc 1 H, ‖symb (ray X d h) ξ‖ ≤ δ

def repeats (H : ℕ) : ℕ → List ℕ
  | 0 => []
  | t+1 => (Icc 1 H).toList ++ repeats H t

lemma repeats_len (H t : ℕ) : (repeats H t).length = t*H := by
  induction t with
  | zero => simp [repeats]
  | succ t ih =>
    simp only [repeats,List.length_append,length_toList,Nat.card_Icc,ih,Nat.add_mul]
    omega

lemma repeats_pos {h : ℕ} (hh : h ∈ repeats H t) : h ∈ Icc 1 H := by
  induction t with
  | zero => simp [repeats] at hh
  | succ t ih =>
    rw [repeats,List.mem_append,mem_toList] at hh
    exact hh.elim id ih

lemma sweep_append (d : ℕ) (s r : List ℕ) (g : ZMod X → ℝ) :
    sweep d (s++r) g = sweep d s (sweep d r g) := by
  induction s with
  | nil => rfl
  | cons h s ih => simp only [List.cons_append,sweep,ih]

variable [NeZero X]

lemma coeff_stroke (d h : ℕ) (g : ZMod X → ℝ) (ξ : ZMod X) :
    ‖coeff (stroke d h g) ξ‖ =
      (1-amp (ray X d h) ξ)*‖coeff g ξ‖ := by
  simpa only [pow_one,drag,stroke] using norm_drag (ray X d h) g ξ 1

lemma coeff_sweep (d : ℕ) (s : List ℕ) (g : ZMod X → ℝ) (ξ : ZMod X) :
    ‖coeff (sweep d s g) ξ‖ ≤ ‖coeff g ξ‖ := by
  induction s with
  | nil => exact le_rfl
  | cons h s ih =>
    rw [sweep,coeff_stroke]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ (amp_nn _ _))).trans ih


end
end Linnik2.Inlet

end

/- InletFaint -/
section
namespace Linnik2.Inlet
open Finset Real Filter Function Wheel Sieve Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h t q l H p W : ℕ} {f g z v : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ}
open Sieve.Shell (exponent)
open Pier GridCS Model Skew.Band.Mean Mast Marina Spectral
variable {P₀ : Setting} {Y : Stream} {U : Set (ZMod X → ℝ)}

variable [NeZero X] {ξ : ZMod X}

lemma coeff_single (d : ℕ) (s : List ℕ) (g : ZMod X → ℝ) (ξ : ZMod X) (hh : h ∈ s) :
    ‖coeff (sweep d s g) ξ‖ ≤ (1-amp (ray X d h) ξ)*‖coeff g ξ‖ := by
  induction s with
  | nil => simp at hh
  | cons u s ih =>
    rw [sweep,coeff_stroke]
    rcases List.mem_cons.mp hh with rfl | hh
    · exact mul_le_mul_of_nonneg_left (coeff_sweep ..) (sub_nonneg.mpr (amp_le ..))
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ (amp_nn _ _))).trans (ih hh)

lemma faint (g : ZMod X → ℝ) (hs : ¬Quiet d H δ ξ)
    (hδ : 0 ≤ δ) (t : ℕ) :
    ‖coeff (sweep d (repeats H t) g) ξ‖ ≤ (1-δ^2)^t * ‖coeff g ξ‖ := by
  unfold Quiet at hs
  push Not at hs
  obtain ⟨h,hh,hy⟩ := hs
  have ha : δ^2 ≤ amp (ray X d h) ξ := pow_le_pow_left₀ hδ hy.le 2
  induction t with
  | zero => simp [repeats,sweep]
  | succ t ih =>
    rw [repeats,sweep_append,pow_succ',mul_assoc]
    refine (coeff_single d _ _ ξ (h:=h) (mem_toList.mpr hh)).trans ?_
    exact mul_le_mul (sub_le_sub_left ha _) ih (norm_nonneg _)
      (sub_nonneg.mpr (ha.trans (amp_le ..)))


end
end Linnik2.Inlet

end

/- InletTrace -/
section
namespace Linnik2.Inlet
open Finset Real Filter Function Wheel Sieve Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h t q l H p W : ℕ} {f g z v : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ}
open Sieve.Shell (exponent)
open Pier GridCS Model Skew.Band.Mean Mast Marina Spectral
variable {P₀ : Setting} {Y : Stream} {U : Set (ZMod X → ℝ)}

variable [NeZero X]

def report (w : ZMod X → ℂ) (f : ZMod X → ℝ) := ∑ ξ, coeff f ξ * conj (w ξ)

def prune (d H : ℕ) (δ : ℝ) (g : ZMod X → ℝ) (ξ : ZMod X) :=
  if Quiet d H δ ξ then coeff g ξ else 0

lemma thin_size (d H : ℕ) (δ : ℝ) (t : ℕ) (g : ZMod X → ℝ) :
    ∑ ξ, ‖prune d H δ (sweep d (repeats H t) g) ξ‖^2 ≤ size g := by
  rw [parseval_size]
  refine sum_le_sum fun ξ _ => ?_
  unfold prune
  split
  · exact pow_le_pow_left₀ (norm_nonneg _) (coeff_sweep ..) _
  simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (‖coeff g ξ‖)

lemma trace_loss (d H : ℕ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (t : ℕ) (g f : ZMod X → ℝ) :
    let u := sweep d (repeats H t) g
    ‖(pair u f:ℂ)-report (prune d H δ u) f‖ ≤
      (1-δ^2)^t * Real.sqrt (size g * size f) := by
  have hp : 0 ≤ (1-δ^2)^t := pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hδ hδ')) _
  dsimp only
  rw [pair_symm,parseval,report,←sum_sub_distrib,parseval_size,parseval_size]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq univ
      (fun ξ => ‖coeff g ξ‖) (fun ξ => ‖coeff f ξ‖))) hp))
  rw [mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  unfold prune
  split
  · rw [sub_self,norm_zero]
    positivity
  rename_i hq
  rw [map_zero,mul_zero,sub_zero,norm_mul,RCLike.norm_conj,mul_comm,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (faint g hq hδ t) (norm_nonneg _)


end
end Linnik2.Inlet

end

/- InletRates -/
section
namespace Linnik2.Inlet
open Finset Real Filter Function Wheel Sieve Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h t q l H p W : ℕ} {f g z v : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ}
open Sieve.Shell (exponent)
open Pier GridCS Model Skew.Band.Mean Mast Marina Spectral
variable {P₀ : Setting} {Y : Stream} {U : Set (ZMod X → ℝ)}

lemma select_c (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c : ℕ, (1-δ^2)^c ≤ (2:ℝ)⁻¹^2 := by
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (pow_le_one₀ hδ.le hδ' (n:=2))) (sub_lt_self (1:ℝ) (by positivity))
  exact (hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < (2:ℝ)⁻¹^2))).exists

def ticks (c H : ℕ) := 2*(c*H)+1

lemma pay_sweep (c t H : ℕ) :
    3^(c*t*H)*((2:ℝ)⁻¹^(ticks c H*t)) ≤ (2:ℝ)⁻¹^t := by
  rw [show ticks c H*t = 2*(c*t*H)+t by unfold ticks;ring,pow_add,←mul_assoc,
    pow_mul ((2:ℝ)⁻¹),←mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

lemma pay_loss {c : ℕ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hc : (1-δ^2)^c ≤ (2:ℝ)⁻¹^2) (_hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop, (1-δ^2)^(c*t)*Real.sqrt (D*(t:ℝ)^2) ≤ (2:ℝ)⁻¹^t := by
  filter_upwards [Moor.block_limit 1 D] with t ht
  have he : Real.sqrt (D*(t:ℝ)^2) ≤ 2^t := by
    have hp := one_le_pow₀ (n:=t) (by norm_num : (1:ℝ) ≤ 2)
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [ht,hp,show (0:ℝ) ≤ D*t^2 by positivity]⟩
  rw [pow_mul]
  refine (mul_le_mul (pow_le_pow_left₀
    (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hδ hδ')) _) hc _) he
    (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [←mul_pow]
  norm_num


end
end Linnik2.Inlet

end

/- InletExchange -/
section
namespace Linnik2.Inlet
open Finset Real Filter Function Wheel Sieve Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h t q l H p W : ℕ} {f g z v : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ}
open Sieve.Shell (exponent)
open Pier GridCS Model Skew.Band.Mean Mast Marina Spectral
variable {P₀ : Setting} {Y : Stream} {U : Set (ZMod X → ℝ)}

lemma near_ray [DecidableEq I] [Nonempty I] (p : Setting) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × I)) < k) (hu : 2*exponent (Vertex Unit) < k)
    (b : ℕ) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    Near (row I (wheel n.factorial*N) d k b)
      (shift (-ray _ d h) (p.wide n N-omegaW n.factorial)) ε := by
  filter_upwards [p.exchange hd hh hk hu he,eventually_ge_atTop b] with n hn hb
  filter_upwards [hn] with N hN
  intro _ f hf
  obtain ⟨a,ha,hc,u,hc',rfl⟩ := hf
  have hv := hN a ha (fun i j => (hc i j).trans hb) u hc' 1
    (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
  rw [one_mul,pair_adj,pair_symm] at hv
  exact hv

lemma near_all [DecidableEq I] [Nonempty I] (p : Setting) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × I)) < k) (hu : 2*exponent (Vertex Unit) < k)
    (b H : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ h ∈ Icc 1 H,
    Near (row I (wheel n.factorial*N) d k b)
      (shift (-ray _ d h) (p.wide n N-omegaW n.factorial)) ε := by
  filter_upwards [(eventually_all_finset (Icc 1 H)).mpr (fun _ hh =>
    near_ray p hd hk hu b (mem_Icc.mp hh).1 he)] with n hn
  filter_upwards [(eventually_all_finset (Icc 1 H)).mpr hn] with N hN
  intro _ h hh
  exact hN h hh


end
end Linnik2.Inlet

end

/- InletShield -/
section
namespace Linnik2.Inlet
open Finset Real Filter Function Wheel Sieve Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h t q l H p W : ℕ} {f g z v : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ}
open Sieve.Shell (exponent)
open Pier GridCS Model Skew.Band.Mean Mast Marina Spectral
variable {P₀ : Setting} {Y : Stream} {U : Set (ZMod X → ℝ)}

variable [NeZero X]

def Shield (U : Set (ZMod X → ℝ)) (z : ZMod X → ℝ) (d H : ℕ) (δ ε B : ℝ) :=
  ∃ w : ZMod X → ℂ, (∑ ξ, ‖w ξ‖^2) ≤ B ∧ (∀ ξ, w ξ ≠ 0 → Quiet d H δ ξ) ∧
    ∀ f ∈ U, ‖(pair z f:ℂ)-report w f‖ ≤ ε

theorem shield [NeZero (span d X)] {c : ℕ}
    (hu : Stable U) (hf : ∀ f ∈ U, size f ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hr : Moor.Replica U z ((2:ℝ)⁻¹^(ticks c H*t)) B)
    (ha : ∀ h ∈ Icc 1 H, Near U (shift (-ray X d h) z) ((2:ℝ)⁻¹^(ticks c H*t)))
    (hB : (1-δ^2)^(c*t)*Real.sqrt B ≤ (2:ℝ)⁻¹^t) :
    Shield U z d H δ (2*(2:ℝ)⁻¹^t) B := by
  obtain ⟨g,hg,he⟩ := hr
  let v := sweep d (repeats H (c*t)) g
  refine ⟨prune d H δ v,(thin_size d H δ (c*t) g).trans hg,?_,?_⟩
  · intro ξ hξ
    by_contra hq
    exact hξ (ite_eq_right hq)
  intro f hfu
  have hr := Near.sweep (z:=z) (d:=d) hu he (by positivity)
    (repeats H (c*t)) (fun h hh => ha h (repeats_pos hh)) f hfu
  rw [repeats_len,pair_sub] at hr
  refine (norm_sub_le_norm_sub_add_norm_sub _ (pair v f:ℂ) _).trans ?_
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,two_mul]
  refine add_le_add (hr.trans (pay_sweep c t H)) ((trace_loss d H hδ hδ' (c*t) g f).trans
    (le_trans ?_ hB))
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    ((mul_le_of_le_one_right (size_nn g) (hf _ hfu)).trans hg))
    (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hδ hδ')) _)


end
end Linnik2.Inlet

end

/- InletResult -/
section
namespace Linnik2.Inlet
open Finset Real Filter Function Wheel Sieve Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h t q l H p W : ℕ} {f g z v : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ}
open Sieve.Shell (exponent)
open Pier GridCS Model Skew.Band.Mean Mast Marina Spectral
variable {P₀ : Setting} {Y : Stream} {U : Set (ZMod X → ℝ)}

theorem screened [DecidableEq I] [Nonempty I] (p : Setting) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × I)) < k+1) (hu : 2*exponent (Vertex Unit) < k+1)
    (b H : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Shield (row I (wheel n.factorial*N) d (k+1) b)
        (p.wide n N-omegaW n.factorial) d H δ (2*(2:ℝ)⁻¹^t) (B*(t:ℝ)^2) := by
  obtain ⟨D,hD,hr⟩ := replica p hd hk b
  obtain ⟨c,hc⟩ := select_c hδ hδ'
  have hv : 0 < ticks c H := Nat.succ_pos _
  let B := D*(ticks c H:ℝ)^2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [(dilation hv).eventually hr,pay_loss hδ.le hδ' hc hB.le] with t ht he
  filter_upwards [ht,near_all p hd hk hu b H
    (by positivity : 0 < (2:ℝ)⁻¹^(ticks c H*t))] with n hn ha
  filter_upwards [hn,ha,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N h₁ h₂ hS
  intro _
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  apply shield (row_stable I _ _ _ _) row_size hδ.le hδ' _ h₂ he
  unfold B
  rw [mul_assoc,←mul_pow,←Nat.cast_mul]
  exact h₁


end
end Linnik2.Inlet

end

/- LadderTrace -/
section
namespace Linnik2.Ladder
open Finset
noncomputable section

def line (c : ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  (∑ i ∈ range (n+1), c * (x i)^2) - ∑ i ∈ range n, 0.36*x i*x (i+1)

lemma line_succ (c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    line c x (n+1) = line c x n + c*(x (n+1))^2 - 0.36*x n*x (n+1) := by
  unfold line
  rw [sum_range_succ,sum_range_succ (fun i => 0.36*x i*x (i+1)) n]
  ring

lemma pair {c b : ℝ} (p : 0 < c-b) (d : 0.36^2 ≤ c^2-b^2) (u v : ℝ) :
    0.36*u*v ≤ (c-b)/2*u^2 + (c+b)/2*v^2 := by
  apply le_of_mul_le_mul_left _ p
  nlinarith only [sq_nonneg ((c-b)*u-0.36*v),mul_le_mul_of_nonneg_right d (sq_nonneg v)]

lemma trace_aux {c b : ℝ} (p : 0 < c-b) (d : 0.36^2 ≤ c^2-b^2)
    (x : ℕ → ℝ) (n : ℕ) :
    (c+b)/2*(x n)^2 ≤ line c x n ∧
    ∀ i ≤ n, b*(x i)^2+(c-b)/2*(x n)^2 ≤ line c x n := by
  induction n with
  | zero =>
    simp only [line,Nat.zero_add,range_one,sum_singleton,range_zero,sum_empty,sub_zero,Nat.le_zero]
    have k := mul_nonneg p.le (sq_nonneg (x 0))
    constructor
    · linarith only [k]
    rintro _ rfl
    linarith only [k]
  | succ n ih =>
    rw [line_succ]
    have v : (c+b)/2*(x (n+1))^2 ≤ line c x n + c*(x (n+1))^2 - 0.36*x n*x (n+1) := by
      linarith only [ih.1,pair p d (x (n+1)) (x n)]
    refine ⟨v,fun i hi => ?_⟩
    rcases hi.eq_or_lt with h|h
    · rw [h]
      linarith only [v]
    linarith only [ih.2 i (Nat.le_of_lt_succ h),pair p d (x n) (x (n+1))]

lemma trace {c b : ℝ} (p : 0 < c-b) (d : 0.36^2 ≤ c^2-b^2)
    (x : ℕ → ℝ) {i n : ℕ} (h : i ≤ n) : b*(x i)^2 ≤ line c x n :=
  (le_add_of_nonneg_right (mul_nonneg (half_pos p).le (sq_nonneg _))).trans
    ((trace_aux p d x n).2 i h)

end
end Linnik2.Ladder

end

/- LadderCost -/
section
namespace Linnik2.Ladder
open Finset
noncomputable section

def cost (x y : ℕ → ℝ) (n : ℕ) :=
  (∑ i ∈ range (n+1), ((x i)^2 + (y i)^2 - 0.36*x i*y i)) -
    ∑ i ∈ range n, 0.36*(x i * x (i+1) + y i * y (i+1))

lemma cost_eq (x y : ℕ → ℝ) (n : ℕ) :
    2*cost x y n = line 0.82 (fun j => x j + y j) n + line 1.18 (fun j => x j - y j) n := by
  unfold cost line
  rw [mul_sub,mul_sum,mul_sum,sub_add_sub_comm,← sum_add_distrib,← sum_add_distrib]
  exact congrArg₂ (· - ·) (sum_congr rfl fun i _ => by ring) (sum_congr rfl fun i _ => by ring)

lemma mix (u v : ℝ) :
    2*u^2 ≤ 1.124 * (0.7367*(u+v)^2 + 1.1235*(u-v)^2) := by
  nlinarith only [sq_nonneg (0.7367*(u+v)-1.1235*(u-v)),sq_nonneg u]

lemma column (x y : ℕ → ℝ) {i n : ℕ} (h : i ≤ n) :
    (x i)^2 ≤ 1.124 * cost x y n := by
  have a := trace (show 0 < (0.82:ℝ)-0.7367 by norm_num)
    (by norm_num) (fun j => x j + y j) h
  have b := trace (show 0 < (1.18:ℝ)-1.1235 by norm_num)
    (by norm_num) (fun j => x j - y j) h
  linarith only [a,b,cost_eq x y n,mix (x i) (y i)]

lemma column' (x y : ℕ → ℝ) {i n : ℕ} (h : i ≤ n) :
    (y i)^2 ≤ 1.124 * cost x y n := by
  rw [show cost x y n = cost y x n by
    unfold cost
    exact congrArg₂ (· - ·) (sum_congr rfl fun i _ => by ring)
      (sum_congr rfl fun i _ => by ring)]
  exact column _ _ h

end
end Linnik2.Ladder

end

/- LadderEnergy -/
section
namespace Linnik2.Ladder
open Finset
noncomputable section

def node (x y : ℕ → ℝ) (i : ℕ) := 0.46*(x i ^2 + y i ^2)+0.18*(x i-y i)^2
def edge (x y : ℕ → ℝ) (i : ℕ) := 0.18*((x i-x (i+1))^2 + (y i-y (i+1))^2)
def endCost (x y : ℕ → ℝ) (i : ℕ) := 0.18*(x i ^2+y i ^2)

lemma cost_parts (x y : ℕ → ℝ) (n : ℕ) :
    cost x y n = (∑ i ∈ range (n+1), node x y i) +
      (∑ i ∈ range n, edge x y i) + endCost x y 0 + endCost x y n := by
  induction n with
  | zero => simp [cost,node,endCost]; ring
  | succ n ih =>
    let d := fun i => (x i)^2 + (y i)^2 - 0.36*x i*y i
    let e := fun i => 0.36*(x i*x (i+1)+y i*y (i+1))
    change (∑ i ∈ range (n+1+1), d i) - (∑ i ∈ range (n+1), e i) = _
    rw [sum_range_succ d,sum_range_succ e,sum_range_succ (node x y),sum_range_succ (edge x y)]
    change (∑ i ∈ range (n+1), d i) - (∑ i ∈ range n, e i) = _ at ih
    simp only [d,e,node,edge,endCost] at *
    linarith only [ih]

abbrev Idx := ℕ × Bool
def vertices (n : ℕ) : Finset Idx := range (n+1) ×ˢ univ

lemma left {n : ℕ} {x y : Idx → ℕ → ℝ} {s : ℝ}
    (h : ∀ i ≤ n, 2*s^2 ≤ (x (i,false) i)^2 + (y (i,true) i)^2) :
    (2*((n:ℝ)+1))*s^2 ≤ 1.124 * ∑ a ∈ vertices n, cost (x a) (y a) n := by
  have e : 2*((n:ℝ)+1)*s^2 = ∑ _ ∈ range (n+1), 2*s^2 := by
    rw [sum_const,nsmul_eq_mul,card_range]; push_cast; ring
  rw [e,vertices,sum_product,mul_sum]
  refine sum_le_sum ?_
  intro i hi
  have j := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Fintype.sum_bool]
  linarith only [h i j,column (x (i,false)) (y (i,false)) j,
    column' (x (i,true)) (y (i,true)) j]

end
end Linnik2.Ladder

end

/- LadderBound -/
section
namespace Linnik2.Ladder
open Finset
noncomputable section

structure Test (n : ℕ) (A B s : ℝ) where
  x : Idx → ℕ → ℝ
  y : Idx → ℕ → ℝ
  diag : ∀ i ≤ n, 2*s^2 ≤ (x (i,false) i)^2 + (y (i,true) i)^2
  mass : ∀ i ≤ n, (∑ a ∈ vertices n, (x a i ^ 2 + y a i ^ 2)) ≤ 2*A
  rung : ∀ i ≤ n, (∑ a ∈ vertices n, (x a i - y a i)^2) ≤ 2*(A-B)
  sides : ∀ i < n, (∑ a ∈ vertices n, ((x a i-x a (i+1))^2 + (y a i-y a (i+1))^2))
    ≤ 4*(A-B)

namespace Test
variable {n : ℕ} {A B s : ℝ} (t : Test n A B s)

lemma upper_node {i : ℕ} (p : i ≤ n) :
    ∑ a ∈ vertices n, node (t.x a) (t.y a) i ≤ 1.28*A-0.36*B := by
  unfold node
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  linarith only [t.mass i p,t.rung i p]

lemma upper_edge {i : ℕ} (p : i < n) :
    ∑ a ∈ vertices n, edge (t.x a) (t.y a) i ≤ 0.72*(A-B) := by
  unfold edge
  rw [←mul_sum]
  linarith only [t.sides i p]

lemma upper_end {i : ℕ} (p : i ≤ n) :
    ∑ a ∈ vertices n, endCost (t.x a) (t.y a) i ≤ 0.36*A := by
  unfold endCost
  rw [←mul_sum]
  linarith only [t.mass i p]

lemma upper :
    (∑ a ∈ vertices n, cost (t.x a) (t.y a) n) ≤
      2*(n+1:ℝ)*(A-0.54*B) + 0.72*B := by
  simp only [cost_parts,sum_add_distrib]
  rw [sum_comm (s:=vertices n) (t:=range (n+1)),sum_comm (s:=vertices n) (t:=range n)]
  have p := sum_le_sum (s:=range (n+1)) fun i hi =>
    t.upper_node (Nat.le_of_lt_succ (mem_range.mp hi))
  have q := sum_le_sum (s:=range n) fun i hi => t.upper_edge (mem_range.mp hi)
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] at p
  rw [sum_const,nsmul_eq_mul,card_range] at q
  linarith only [p,q,t.upper_end (Nat.zero_le n),t.upper_end (le_refl n)]

include t in
theorem simple : (n+1:ℝ)*(s^2 - 1.124*(A-0.54*B)) ≤ 0.40464*B := by
  linarith only [t.upper,left t.diag]

end Test

theorem cap {A B s : ℝ} (h : ∀ n, Nonempty (Test n A B s)) :
    s^2 ≤ 1.124*(A-0.54*B) := by
  by_contra! z
  have p := sub_pos.mpr z
  obtain ⟨n,u⟩ := exists_nat_gt ((0.40464*B)/(s^2 - 1.124*(A-0.54*B)))
  rw [div_lt_iff₀ p] at u
  let t := Classical.choice (h n)
  linarith only [t.simple,u,p]


end
end Linnik2.Ladder

end

/- CairnCore -/
section
namespace Linnik2.Cairn
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

def On (S : Set I) (w : I → ℂ) := ∀ i, w i ≠ 0 → i ∈ S

omit [Fintype I] in
lemma On.mul (hw : On S w) (v : I → ℂ) : On S (w*v) := by
  intro i hi
  exact hw i (fun hz => hi (by rw [Pi.mul_apply,hz,zero_mul]))

def energy (w : I → ℂ) := ∑ i, ‖w i‖^2

def ell (w : I → ℂ) := Real.sqrt (energy w)

lemma energy_nn (w : I → ℂ) : 0 ≤ energy w := sum_nonneg fun _ _ => sq_nonneg _
lemma ell_nn (w : I → ℂ) : 0 ≤ ell w := Real.sqrt_nonneg _
lemma ell_sq (w : I → ℂ) : ell w^2 = energy w := Real.sq_sqrt (energy_nn w)

lemma ell_mul (hw : On S w) (hv : ∀ i ∈ S, ‖v i‖ ≤ B) (hb : 0 ≤ B) :
    ell (w*v) ≤ B*ell w := by
  apply le_of_sq_le_sq _ (mul_nonneg hb (ell_nn _))
  rw [mul_pow,ell_sq,ell_sq,energy,energy,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  rw [Pi.mul_apply,norm_mul,mul_comm,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv i (hw i hi)) _)
    (sq_nonneg _)

def hit (K : I → I → ℂ) (w h : I → ℂ) := ∑ i, ∑ j, K i j * w i * h j

def Bound (S T : Set I) (K : I → I → ℂ) (q : ℝ) :=
  ∀ w h, On S w → On T h → ‖hit K w h‖ ≤ q*ell w*ell h

lemma Bound.le (hK : Bound S T K q) (hs : q ≤ s) : Bound S T K s :=
  fun w h hw hh => (hK w h hw hh).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (ell_nn _)) (ell_nn _))


end
end Linnik2.Cairn

end

/- CairnAverage -/
section
namespace Linnik2.Cairn
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

def Wallet (S : Set I) (u : J → I → ℂ) (A : ℝ) :=
  ∀ i ∈ S, (𝔼 j, ‖u j i‖^2) ≤ A

lemma Wallet.energy_le {u : J → I → ℂ}
    (hu : Wallet S u A) (hw : On S w) :
    (𝔼 j, ell (w*u j)^2) ≤ A * energy w := by
  simp only [ell_sq,energy,Pi.mul_apply,norm_mul,mul_pow]
  rw [expect_sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_expect,mul_comm]
  by_cases hi : w i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_right (hu _ (hw i hi)) (sq_nonneg _)

def tap (K : I → I → ℂ) (w h : I → ℂ) (u v : J → I → ℂ) :=
  𝔼 j, hit K (w*u j) (h*v j)

lemma Bound.lifted {u v : J → I → ℂ} (hK : Bound S T K q)
    (hw : On S w) (hh : On T h) (hu : Wallet S u A) (hv : Wallet T v B) :
    ‖tap K w h u v‖^2 ≤ (q*ell w*ell h)^2*A*B := by
  have he : ‖tap K w h u v‖ ≤ q*(𝔼 j, ell (w*u j)*ell (h*v j)) := by
    rw [mul_expect]
    refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le_expect fun j _ => ?_)
    rw [←mul_assoc]
    exact hK _ _ (hw.mul _) (hh.mul _)
  have ha := hu.energy_le hw
  have hb := hv.energy_le hh
  have hn := expect_nonneg (s:=univ) (fun j _ => sq_nonneg (ell (w*u j)))
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left ((expect_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul ha hb (expect_nonneg fun _ _ => sq_nonneg _) (hn.trans ha)))
    (sq_nonneg q)).trans_eq ?_
  simp only [mul_pow,ell_sq]
  ring


end
end Linnik2.Cairn

end

/- CairnGram -/
section
namespace Linnik2.Cairn
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

lemma conj_avg (f : J → ℂ) : conj (𝔼 j, f j) = 𝔼 j, conj (f j) := by
  simp only [expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

lemma real_avg (f : J → ℂ) : (𝔼 j, f j).re = 𝔼 j, (f j).re := by
  simp only [expect_eq_sum_div_card]
  rw [←Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum]

lemma square_real (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma gram_formula (E : Finset O) (z : O → ℂ) (f : O → J → ℂ) :
    (𝔼 j, ‖∑ a ∈ E, z a * f a j‖^2) =
      ∑ a ∈ E, ∑ b ∈ E, (z a * conj (z b) * 𝔼 j, f a j * conj (f b j)).re := by
  simp only [square_real,map_sum,map_mul,sum_mul,mul_sum,Complex.re_sum,expect_sum_comm,
    mul_expect,real_avg]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => expect_congr rfl fun j _ => ?_
  ring_nf

lemma gram_scalar (E : Finset O) (z : O → ℂ) (δ : ℝ) :
    (∑ a ∈ E, ∑ b ∈ E, ((if a=b then ‖z a‖^2 else 0)+δ*‖z a‖*‖z b‖)) =
      (∑ a ∈ E, ‖z a‖^2)+δ*(∑ a ∈ E, ‖z a‖)^2 := by
  simp only [sum_add_distrib,sum_ite_eq,←mul_sum]
  rw [sum_congr (f:=fun a => if a ∈ E then ‖z a‖^2 else 0) (g:=fun a => ‖z a‖^2)
    (s₁:=E) rfl (fun a ha => ite_eq_left ha),←sum_mul,←mul_sum,sq (∑ a ∈ E, ‖z a‖)]
  ring


end
end Linnik2.Cairn

end

/- CairnOrth -/
section
namespace Linnik2.Cairn
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

structure Spaced (E : Finset O) (f : O → J → ℂ) (δ : ℝ) : Prop where
  unit : ∀ a ∈ E, ∀ j, ‖f a j‖ ≤ 1
  cross : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → ‖𝔼 j, f a j * conj (f b j)‖ ≤ δ

variable {E : Finset O} {f : O → J → ℂ} [Nonempty J]

lemma Spaced.row (hf : Spaced E f δ) (hd : 0 ≤ δ) (z : O → ℂ)
    (a : O) (ha : a ∈ E) (b : O) (hb : b ∈ E) :
    (z a * conj (z b) * 𝔼 j, f a j * conj (f b j)).re ≤
      (if a=b then ‖z a‖^2 else 0)+δ*‖z a‖*‖z b‖ := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  split
  · subst b
    have hl : ‖𝔼 j, f a j * conj (f a j)‖ ≤ 1 := by
      refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun j _ => ?_)
      rw [norm_mul,RCLike.norm_conj,←sq]
      exact pow_le_one₀ (norm_nonneg _) (hf.unit a ha j)
    rw [←sq]
    exact (mul_le_of_le_one_right (sq_nonneg _) hl).trans (le_add_of_nonneg_right
      (by positivity))
  rename_i h
  rw [zero_add,mul_comm,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hf.cross _ ha _ hb h) (norm_nonneg _)) (norm_nonneg _)

lemma Spaced.budget (hf : Spaced E f δ) (hd : 0 ≤ δ) (z : O → ℂ) :
    (𝔼 j, ‖∑ a ∈ E, z a * f a j‖^2) ≤ (1+δ*E.card)*(∑ a ∈ E, ‖z a‖^2) := by
  rw [gram_formula]
  refine (sum_le_sum fun a ha => sum_le_sum fun b hb => hf.row hd z a ha b hb).trans ?_
  rw [gram_scalar,add_mul,one_mul,mul_assoc]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hd
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) (fun a => ‖z a‖)


end
end Linnik2.Cairn

end

/- CairnBessel -/
section
namespace Linnik2.Cairn
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

def mix (E : Finset O) (u : O → J → I → ℂ) (z : O → ℂ) (j : J) (i : I) :=
  ∑ a ∈ E, z a * u a j i

lemma mixed (E : Finset O) (K : I → I → ℂ) (w h : I → ℂ)
    (u : O → J → I → ℂ) (z : O → ℂ) (v : J → I → ℂ) :
    tap K w h (mix E u z) v = ∑ a ∈ E, z a * tap K w h (u a) v := by
  simp only [tap,hit,Pi.mul_apply,mix,mul_expect,mul_sum,sum_mul]
  rw [←expect_sum_comm]
  refine expect_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def Grid (S : Set I) (E : Finset O) (u : O → J → I → ℂ) (δ : ℝ) :=
  ∀ i ∈ S, Spaced E (fun a j => u a j i) δ

lemma Bound.bessel [Nonempty J] {v : J → I → ℂ} {u : O → J → I → ℂ}
    {E : Finset O} (hK : Bound S T K q) (hw : On S w) (hh : On T h)
    (hg : Grid S E u δ) (hd : 0 ≤ δ) (hv : Wallet T v A) (ha : 0 ≤ A) :
    (∑ a ∈ E, ‖tap K w h (u a) v‖^2) ≤ (q*ell w*ell h)^2*(1+δ*E.card)*A := by
  let z := fun a => conj (tap K w h (u a) v)
  let b := ∑ a ∈ E, ‖tap K w h (u a) v‖^2
  have hb : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
  have hm : Wallet S (mix E u z) ((1+δ*E.card)*b) := by
    intro i hi
    simpa only [z,b,mix,RCLike.norm_conj] using (hg i hi).budget hd z
  have he : tap K w h (mix E u z) v = (b:ℂ) := by
    simp only [mixed,z,b,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]
  have ht := hK.lifted hw hh hm hv
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb,sq b] at ht
  change b ≤ _
  rcases hb.eq_or_lt with he' | hb'
  · rw [←he']
    positivity
  apply le_of_mul_le_mul_right _ hb'
  exact ht.trans_eq (by ring)


end
end Linnik2.Cairn

end

/- CairnCenter -/
section
namespace Linnik2.Cairn
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

def cent (v : J → I → ℂ) (j : J) (i : I) := v j i - 𝔼 l, v l i

lemma sub_sq (u v : ℂ) : ‖u-v‖^2 = ‖u‖^2+‖v‖^2-2*(v*conj u).re := by
  simp only [square_real,map_sub,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im]
  ring

variable [Nonempty J] {f g : J → I → ℂ}

omit [Fintype I] in
lemma variance (f : J → I → ℂ) (i : I) :
    (𝔼 j, ‖cent f j i‖^2) = (𝔼 j, ‖f j i‖^2) - ‖𝔼 j, f j i‖^2 := by
  simp only [cent,sub_sq,expect_sub_distrib,expect_add_distrib,expect_const univ_nonempty,
    ←mul_expect,←real_avg,←conj_avg]
  rw [←square_real]
  ring

structure Peak (T : Set I) (f : J → I → ℂ) (r : ℝ) : Prop where
  unit : ∀ i ∈ T, ∀ j, ‖f j i‖ = 1
  high : ∀ i ∈ T, r ≤ ‖𝔼 j, f j i‖

def Aligned (T : Set I) (f g : J → I → ℂ) (r : ℝ) :=
  ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i ∈ T, r ≤ (a * 𝔼 j, g j i * conj (f j i)).re

omit [Fintype I] in
lemma Peak.bill (hf : Peak T f r) (hr : 0 ≤ r) : Wallet T (cent f) (1-r^2) := by
  intro i hi
  rw [variance]
  simp only [hf.unit i hi,one_pow,expect_const univ_nonempty]
  exact sub_le_sub_left (pow_le_pow_left₀ hr (hf.high _ hi) _) _

omit [Fintype I] in
lemma Aligned.bill (hf : Peak T f r) (hg : Peak T g r) (ha : Aligned T f g r) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ Wallet T (cent (f-a • g)) (2*(1-r)) := by
  obtain ⟨a,ha,hp⟩ := ha
  refine ⟨a,ha,fun i hi => ?_⟩
  rw [variance]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_sq,norm_mul,ha,hg.unit i hi,hf.unit i hi,
    mul_assoc,expect_sub_distrib,expect_const univ_nonempty,←mul_expect,←real_avg]
  linarith only [hp i hi]


end
end Linnik2.Cairn

end

/- CairnLipschitz -/
section
namespace Linnik2.Cairn
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

def entry (K : I → I → ℂ) (w h : I → ℂ) (u : O → J → I → ℂ)
    (f : J → I → ℂ) (a : O) := ‖tap K w h (u a) (cent f)‖

omit [Fintype I] in
lemma cent_linear (f g : J → I → ℂ) (a : ℂ) :
    cent (f-a • g) = cent f - a • cent g := by
  funext j i
  simp only [cent,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,expect_sub_distrib,←mul_expect]
  ring

lemma tap_linear (K : I → I → ℂ) (w h : I → ℂ) (v f g : J → I → ℂ) (a : ℂ) :
    tap K w h v (f-a • g) = tap K w h v f - a*tap K w h v g := by
  simp only [tap,hit,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_expect,
    ←expect_sub_distrib,mul_sum,←sum_sub_distrib]
  refine expect_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

variable [Nonempty J] {u' : O → J → I → ℂ} {f g : J → I → ℂ} {E : Finset O}

lemma Bound.edge (hK : Bound S T K q) (hw : On S w) (hh : On T h)
    (hg : Grid S E u' δ) (hd : 0 ≤ δ) (hr : r ≤ 1)
    (hf : Peak T f r) (hp : Peak T g r) (ha : Aligned T f g r) :
    (∑ a ∈ E, (entry K w h u' f a-entry K w h u' g a)^2) ≤
      (q*ell w*ell h)^2*(1+δ*E.card)*(2*(1-r)) := by
  obtain ⟨b,hb,he⟩ := ha.bill hf hp
  refine le_trans ?_ (hK.bessel hw hh hg hd he (by linarith))
  refine sum_le_sum fun a _ => ?_
  rw [cent_linear,tap_linear]
  have hl := abs_norm_sub_norm_le (tap K w h (u' a) (cent f)) (b*tap K w h (u' a) (cent g))
  rw [norm_mul,hb,one_mul] at hl
  simpa only [sq_abs,entry] using pow_le_pow_left₀ (abs_nonneg _) hl 2


end
end Linnik2.Cairn

end

/- LedgeShape -/
section
namespace Linnik2.Cairn
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Ladder (vertices Idx)
variable {U V : Idx → J → I → ℂ}

structure Peaks (T : Set I) (V : Idx → J → I → ℂ) (n : ℕ) (r : ℝ) : Prop where
  own : ∀ i ≤ n, ∀ b, Peak T (V (i,b)) r
  rung : ∀ i ≤ n, Aligned T (V (i,false)) (V (i,true)) r
  rail : ∀ i < n, ∀ b, Aligned T (V (i,b)) (V (i+1,b)) r

def val (K : I → I → ℂ) (w h : I → ℂ) (U V : Idx → J → I → ℂ)
    (b : Bool) (a : Idx) (i : ℕ) := entry K w h U (V (i,b)) a

def Diag (K : I → I → ℂ) (w h : I → ℂ) (U V : Idx → J → I → ℂ) (n : ℕ) (s : ℝ) :=
  ∀ i ≤ n, 2*s^2 ≤ val K w h U V false (i,false) i ^2 +
                    val K w h U V true (i,true) i ^2

structure Frame (S T : Set I) (K : I → I → ℂ) (w h : I → ℂ) (U V : Idx → J → I → ℂ)
    (q δ r : ℝ) (n : ℕ) : Prop where
  low : Grid S (vertices n) U δ
  high : Peaks T V n r
  nn : 0 ≤ δ
  r0 : 0 ≤ r
  r1 : r ≤ 1
  lhs : On S w
  rhs : On T h
  cost : Bound S T K q

variable [Nonempty J]

def risk (w h : I → ℂ) (q δ : ℝ) (n : ℕ) :=
  (q*ell w*ell h)^2*(1+δ*(vertices n).card)

lemma Frame.node (p : Frame S T K w h U V q δ r n) (i : ℕ) (hi : i ≤ n) (b : Bool) :
    ∑ a ∈ vertices n, val K w h U V b a i ^2 ≤ risk w h q δ n * (1-r^2) :=
  p.cost.bessel p.lhs p.rhs p.low p.nn ((p.high.own i hi b).bill p.r0)
    (sub_nonneg.mpr (pow_le_one₀ p.r0 p.r1))


end
end Linnik2.Cairn

end

/- LedgePacket -/
section
namespace Linnik2.Cairn
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Ladder (vertices Idx)
variable {U V : Idx → J → I → ℂ}

variable [Nonempty J]

def Frame.test (p : Frame S T K w h U V q δ r n) (hD : Diag K w h U V n s) :
    Ladder.Test n (risk w h q δ n * (1-r^2)) (risk w h q δ n * (r-r^2)) s where
  x := val K w h U V false
  y := val K w h U V true
  diag := hD
  mass i hi := by
    rw [sum_add_distrib,two_mul]
    exact add_le_add (p.node i hi false) (p.node i hi true)
  rung i hi := by
    refine (p.cost.edge p.lhs p.rhs p.low p.nn p.r1 (p.high.own i hi false)
      (p.high.own i hi true) (p.high.rung i hi)).trans_eq ?_
    unfold risk
    ring
  sides i hi := by
    have h (b : Bool) := p.cost.edge p.lhs p.rhs p.low p.nn p.r1 (p.high.own i hi.le b)
      (p.high.own (i+1) hi b) (p.high.rail i hi b)
    rw [sum_add_distrib]
    refine (add_le_add (h false) (h true)).trans_eq ?_
    unfold risk
    ring

def ticket (n : ℕ) (r : ℝ) :=
  ((n:ℝ)+1)*1.124*((1-r^2)-0.54*(r-r^2)) + 0.40464*(r-r^2)

lemma Frame.rate (p : Frame S T K w h U V q δ r n) (hD : Diag K w h U V n s) :
    ((n:ℝ)+1)*s^2 ≤ risk w h q δ n * ticket n r := by
  unfold ticket
  linarith only [(p.test hD).simple]


end
end Linnik2.Cairn

end

/- LedgeConstant -/
section
namespace Linnik2.Cairn
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Ladder (vertices Idx)
variable {U V : Idx → J → I → ℂ}

lemma count_vertices (n : ℕ) : (vertices n).card = 2*(n+1) := by
  simp [Ladder.vertices,mul_comm]

def Rate (n : ℕ) (δ r s : ℝ) :=
  (1+δ*(vertices n).card) * ticket n r ≤ ((n:ℝ)+1)*s^2

lemma nominal : Rate 149 0.00000001 0.684 0.6839 := by
  rw [Rate,count_vertices,ticket]
  norm_num

lemma Frame.cap [Nonempty J] (p : Frame S T K w h U V q δ r n)
    (hD : Diag K w h U V n A) (hb : Rate n δ r s) (hs : 0 ≤ s) (hq : 0 ≤ q) :
    A ≤ s * (q*ell w*ell h) := by
  have hl := mul_nonneg (mul_nonneg hq (ell_nn w)) (ell_nn h)
  apply le_of_sq_le_sq _ (mul_nonneg hs hl)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)+1 by positivity)
  refine (p.rate hD).trans ?_
  rw [risk,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  ring

lemma diag_scalar {x y : ℝ}
    (hz : 2*A ≤ x+y) : 2*A^2 ≤ x^2+y^2 ∨ A ≤ 0 := by
  by_cases h : A ≤ 0
  · exact Or.inr h
  left
  nlinarith only [sq_nonneg (x-y),pow_le_pow_left₀ (by linarith : 0 ≤ 2*A) hz 2]


end
end Linnik2.Cairn

end

/- LedgeMean -/
section
namespace Linnik2.Cairn
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Ladder (vertices Idx)
variable {U V : Idx → J → I → ℂ}

def avg (v : J → I → ℂ) (i : I) := 𝔼 j, v j i

lemma tap_cent (K : I → I → ℂ) (w h : I → ℂ) (u v : J → I → ℂ) :
    tap K w h u v - tap K w h u (cent v) = hit K (w*avg u) (h*avg v) := by
  simp only [tap,hit,cent,avg,Pi.mul_apply,expect_sum_comm,←sum_sub_distrib,←expect_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  conv_rhs =>
    arg 1
    rw [mul_expect,mul_expect]
  rw [expect_mul]
  exact expect_congr rfl fun _ _ => by ring

lemma Bound.offset {u v : J → I → ℂ} (hK : Bound S T K q)
    (hw : On S w) (hh : On T h) (hq : 0 ≤ q) (hd : 0 ≤ δ)
    (hu : ∀ i ∈ S, ‖avg u i‖ ≤ δ) (hv : ∀ j ∈ T, ‖avg v j‖ ≤ 1) :
    ‖tap K w h u v - tap K w h u (cent v)‖ ≤ δ*(q*ell w*ell h) := by
  rw [tap_cent]
  refine (hK _ _ (hw.mul _) (hh.mul _)).trans ?_
  have hi := mul_le_mul_of_nonneg_left (ell_mul hw hu hd) hq
  exact (mul_le_mul hi (ell_mul hh hv zero_le_one) (ell_nn _)
    (mul_nonneg hq (mul_nonneg hd (ell_nn _)))).trans_eq (by ring)


end
end Linnik2.Cairn

end

/- LedgeGain -/
section
namespace Linnik2.Cairn
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Ladder (vertices Idx)
variable {U V : Idx → J → I → ℂ}

variable [Nonempty J]

def read (K : I → I → ℂ) (w h : I → ℂ) (U V : Idx → J → I → ℂ)
    (i : ℕ) (b : Bool) := ‖tap K w h (U (i,b)) (V (i,b))‖

lemma Frame.one (p : Frame S T K w h U V q δ r n) (hq : 0 ≤ q)
    (hu : ∀ i ≤ n, ∀ b, ∀ x ∈ S, ‖avg (U (i,b)) x‖ ≤ δ)
    (i : ℕ) (hi : i ≤ n) (b : Bool) :
    read K w h U V i b ≤ val K w h U V b (i,b) i + δ*(q*ell w*ell h) := by
  have hv (y : I) (hy : y ∈ T) : ‖avg (V (i,b)) y‖ ≤ 1 :=
    (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun j _ =>
      ((p.high.own _ hi b).unit y hy j).le)
  have he := p.cost.offset p.lhs p.rhs hq p.nn (hu _ hi b) hv
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he le_rfl)

lemma Frame.gain (p : Frame S T K w h U V q δ r n) (hq : 0 ≤ q)
    (hu : ∀ i ≤ n, ∀ b, ∀ x ∈ S, ‖avg (U (i,b)) x‖ ≤ δ)
    (hm : ∀ i ≤ n, ∀ b, read K w h U V 0 b ≤
      read K w h U V i b + η*(q*ell w*ell h))
    (hb : Rate n δ r s) (hs : 0 ≤ s) :
    (read K w h U V 0 false + read K w h U V 0 true)/2 ≤ (s+δ+η)*(q*ell w*ell h) := by
  let Q := q*ell w*ell h
  let A := (read K w h U V 0 false + read K w h U V 0 true)/2 - (δ+η)*Q
  have hq' := mul_nonneg (mul_nonneg hq (ell_nn w)) (ell_nn h)
  have hi : A ≤ s*Q := by
    by_cases ha : A ≤ 0
    · exact ha.trans (mul_nonneg hs hq')
    apply p.cap _ hb hs hq
    intro i hil
    apply Or.resolve_right (diag_scalar _) ha
    unfold A Q
    linarith only [p.one hq hu i hil false,p.one hq hu i hil true,hm i hil false,hm i hil true]
  unfold A Q at hi
  linarith only [hi]


end
end Linnik2.Cairn

end

/- CragInterval -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

def run (M : ℕ) (f : ℕ → ℂ) (i : ℕ) := 𝔼 j : Fin M, f (i+j.val)

lemma run_formula (M : ℕ) (f : ℕ → ℂ) (i : ℕ) :
    run M f i = (∑ j ∈ range M, f (i+j))/(M:ℂ) := by
  rw [run,expect_eq_sum_div_card,card_univ,Fintype.card_fin,←Fin.sum_univ_eq_sum_range]

lemma run_diff (M : ℕ) (f : ℕ → ℂ) (i : ℕ) :
    run M f (i+1)-run M f i = (f (i+M)-f i)/(M:ℂ) := by
  rw [run_formula,run_formula,←sub_div,←sum_sub_distrib]
  simp only [add_right_comm i 1 _,add_assoc i _ 1]
  rw [sum_range_sub (fun j => f (i+j)),add_zero]

lemma run_bound [NeZero M] (hf : ∀ i, ‖f i‖ ≤ R) (i : ℕ) :
    ‖run M f i - run M f 0‖ ≤ (2*(i:ℝ)/(M:ℝ))*R := by
  induction i with
  | zero => simp
  | succ i ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ (run M f i) _).trans ?_
    rw [run_diff,norm_div,Complex.norm_natCast]
    refine (add_le_add (div_le_div_of_nonneg_right ((norm_sub_le ..).trans
      (add_le_add (hf _) (hf _))) (by positivity)) ih).trans_eq ?_
    push_cast
    ring


end
end Linnik2.Crag

end

/- CragPhase -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

structure Dyadic (ω : ℕ → I → ℂ) : Prop where
  unit : ∀ j x, ‖ω j x‖ = 1
  step : ∀ j x, ω (j+1) x = ω j x ^ 2

def dual (ω : ℕ → I → ℂ) (j : ℕ) (x : I) := conj (ω j x)
def flip (b : Bool) (z : ℂ) := if b then conj z else z
def lane (M : ℕ) (ω : ℕ → I → ℂ) (a : Idx) (j : Fin M) (x : I) :=
  flip a.2 (ω (a.1+j.val) x)

def index (a : Idx) : ℤ := if a.2 then -(2:ℤ)^a.1 else (2:ℤ)^a.1

lemma flip_norm (b : Bool) (z : ℂ) : ‖flip b z‖ = ‖z‖ := by
  unfold flip
  split <;> simp

lemma flip_re (b : Bool) (z : ℂ) : (flip b z).re = z.re := by
  unfold flip
  split <;> simp

lemma unit_inv {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = conj z := by
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  norm_num

omit [Fintype I] in
lemma Dyadic.dual (p : Dyadic ω) : Dyadic (Crag.dual ω) where
  unit j x := by simp [Crag.dual,p.unit]
  step j x := by simp only [Crag.dual,p.step,map_pow]

omit [Fintype I] in
lemma Dyadic.power (p : Dyadic ω) (i j : ℕ) (x : I) :
    ω (i+j) x = ω j x ^ ((2:ℕ)^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add,p.step,ih,pow_succ (2:ℕ) i,pow_mul]

omit [Fintype I] in
lemma Dyadic.at_lane (p : Dyadic ω) (a : Idx) (j : Fin M) (x : I) :
    lane M ω a j x = ω j.val x ^ index a := by
  have he : ((2:ℤ)^a.1) = ↑((2:ℕ)^a.1) := by push_cast; rfl
  rw [lane,flip,p.power,index,he]
  split
  · rw [zpow_neg,zpow_natCast,unit_inv (by rw [norm_pow,p.unit,one_pow])]
  rw [zpow_natCast]


end
end Linnik2.Crag

end

/- CragHigh -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

def Bright (T : Set I) (M : ℕ) (ω : ℕ → I → ℂ) (s : ℝ) :=
  ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ x ∈ T, s ≤ (a*(𝔼 j : Fin M, ω j.val x)).re

def Ramp (T : Set I) (M : ℕ) (ω : ℕ → I → ℂ) (n : ℕ) (r : ℝ) :=
  ∀ b : Bool, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i ≤ n+1, ∀ x ∈ T,
    r ≤ (a*(𝔼 j : Fin M, lane M ω (i,b) j x)).re

omit [Fintype I] in
lemma Bright.ramp [NeZero M] (p : Dyadic ω) (he : Bright T M ω s)
    (hr : r + 2*(↑(n+1:ℕ):ℝ)/M ≤ s) : Ramp T M ω n r := by
  obtain ⟨a,ha,hs⟩ := he
  intro b
  refine ⟨flip b a,by rw [flip_norm,ha],?_⟩
  intro i hi x hx
  have hu := run_bound (M:=M) (f:=fun j => ω j x) (R:=1) (fun _ => (p.unit ..).le) i
  have hb := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi : (i:ℝ) ≤ ↑(n+1:ℕ))
    (show (0:ℝ) ≤ 2 by norm_num))
  rw [mul_one] at hu
  have hc := hu.trans (div_le_div_of_nonneg_right hb (by positivity))
  have hy : (a*run M (fun j => ω j x) 0 - a*run M (fun j => ω j x) i).re ≤
      2*(↑(n+1:ℕ):ℝ)/M := by
    refine (Complex.re_le_norm _).trans ?_
    rw [←mul_sub,norm_mul,ha,one_mul,norm_sub_rev]
    exact hc
  rw [Complex.sub_re] at hy
  have ht : r ≤ (a*run M (fun j => ω j x) i).re := by
    simp only [run,zero_add] at hy ⊢
    linarith only [hr,hs x hx,hy]
  cases b <;> simpa only [lane,flip,↓reduceIte,Bool.false_eq_true,run,
    ←conj_avg,←map_mul,Complex.conj_re] using ht


end
end Linnik2.Crag

end

/- CragLabels -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

lemma index_abs (a : Idx) : (index a).natAbs = (2:ℕ)^a.1 := by
  unfold index
  split <;> simp

lemma index_inj : Injective index := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have he := congrArg Int.natAbs h
  rw [index_abs,index_abs] at he
  have hi : i = j := (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective he
  subst j
  cases b <;> cases c <;> try rfl
  all_goals
    simp only [index,↓reduceIte,Bool.false_eq_true] at h
    have : (0:ℤ) < 2 ^ i := by positivity
    omega

lemma index_cap {a : Idx} (ha : a ∈ vertices n) :
    (index a).natAbs ≤ (2:ℕ)^n := by
  rw [index_abs]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ
    (mem_range.mp (mem_product.mp ha).1))

def Mild (S : Set I) (M H : ℕ) (ω : ℕ → I → ℂ) (δ : ℝ) :=
  ∀ x ∈ S, ∀ l ∈ Icc 1 H, ‖𝔼 j : Fin M, ω j.val x ^ l‖ ≤ δ

omit [Fintype I] in
lemma Mild.apply {H : ℕ} (hs : Mild S M H ω δ) (p : Dyadic ω) (x : I) (hx : x ∈ S)
    (l : ℤ) (hl : l ≠ 0) (hh : l.natAbs ≤ H) :
    ‖𝔼 j : Fin M, ω j.val x ^ l‖ ≤ δ := by
  have ht := hs x hx l.natAbs (mem_Icc.mpr ⟨Int.natAbs_pos.mpr hl,hh⟩)
  rcases (show (l.natAbs:ℤ) = l ∨ (l.natAbs:ℤ) = -l by omega) with h | h
  · rw [←h]
    simpa only [zpow_natCast] using ht
  rw [←neg_neg l,←h]
  simp only [zpow_neg,zpow_natCast]
  have hi (j : Fin M) := unit_inv
    (show ‖ω j.val x ^ l.natAbs‖ = 1 by rw [norm_pow,p.unit,one_pow])
  simp only [hi,←conj_avg,RCLike.norm_conj]
  exact ht


end
end Linnik2.Crag

end

/- CragGrid -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

omit [Fintype I] in
lemma Dyadic.norm (p : Dyadic ω) (a : Idx) (j : Fin M) (x : I) :
    ‖lane M ω a j x‖ = 1 := by rw [lane,flip_norm,p.unit]

omit [Fintype I] in
lemma Mild.grid (hs : Mild S M (2^(n+1)) ω δ) (p : Dyadic ω) :
    Grid S (vertices n) (lane M ω) δ := by
  intro x hx
  refine ⟨fun a _ j => (p.norm a j x).le,?_⟩
  intro a ha b hb hn
  have he : (index a-index b).natAbs ≤ 2^(n+1) := by
    rw [pow_succ,mul_two]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (index_cap ha) (index_cap hb))
  have h := hs.apply p x hx _ (sub_ne_zero.mpr (fun h => hn (index_inj h))) he
  have hz (j : Fin M) : ω j.val x ≠ 0 := norm_ne_zero_iff.mp (by rw [p.unit];exact one_ne_zero)
  have hr (j : Fin M) : (lane M ω b j x)⁻¹ = conj (lane M ω b j x) := unit_inv (p.norm ..)
  refine le_trans (le_of_eq (congrArg norm (expect_congr rfl ?_))) h
  intro j _
  rw [←hr,p.at_lane,p.at_lane,←div_eq_mul_inv,zpow_sub₀ (hz j)]

omit [Fintype I] in
lemma Mild.mean (hs : Mild S M (2^(n+1)) ω δ) (p : Dyadic ω)
    (i : ℕ) (hi : i ≤ n) (b : Bool) (x : I) (hx : x ∈ S) :
    ‖avg (lane M ω (i,b)) x‖ ≤ δ := by
  simp only [avg,p.at_lane]
  apply hs.apply p x hx
  · apply Int.natAbs_pos.mp
    rw [index_abs]
    positivity
  rw [index_abs]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_succ_of_le hi)


end
end Linnik2.Crag

end

/- CragLinks -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

omit [Fintype I] in
lemma Dyadic.rung (p : Dyadic ω) (i : ℕ) (j : Fin M) (x : I) :
    lane M ω (i,true) j x * conj (lane M ω (i,false) j x) =
      lane M ω (i+1,true) j x := by
  simp only [lane,flip,↓reduceIte,Bool.false_eq_true,Nat.succ_add,p.step,map_mul,sq]

lemma one_product {z : ℂ} (hz : ‖z‖ = 1) : z^2*conj z = z := by
  rw [sq,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  norm_num

omit [Fintype I] in
lemma Dyadic.rail (p : Dyadic ω) (i : ℕ) (b : Bool) (j : Fin M) (x : I) :
    lane M ω (i+1,b) j x * conj (lane M ω (i,b) j x) =
      lane M ω (i,b) j x := by
  have he : lane M ω (i+1,b) j x = lane M ω (i,b) j x ^ 2 := by
    cases b <;> simp only [lane,flip,↓reduceIte,Bool.false_eq_true,Nat.succ_add,p.step,map_pow]
  rw [he,one_product (p.norm ..)]

omit [Fintype I] in
lemma Ramp.peaks (h : Ramp T M ω n r) (p : Dyadic ω) :
    Peaks T (lane M ω) n r := by
  constructor
  · intro i hi b
    obtain ⟨a,ha,he⟩ := h b
    refine ⟨fun x _ j => p.norm _ _ _,fun x hx => ?_⟩
    have hl := (he i (Nat.le_succ_of_le hi) x hx).trans (Complex.re_le_norm _)
    rw [norm_mul,ha,one_mul] at hl
    exact hl
  · intro i hi
    obtain ⟨a,ha,he⟩ := h true
    refine ⟨a,ha,fun x hx => ?_⟩
    simp only [p.rung]
    exact he _ (Nat.succ_le_succ hi) x hx
  · intro i hi b
    obtain ⟨a,ha,he⟩ := h b
    refine ⟨a,ha,fun x hx => ?_⟩
    simp only [p.rail]
    exact he i (Nat.le_succ_of_le hi.le) x hx


end
end Linnik2.Crag

end

/- CragSlide -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

def burst (ω : ℕ → I → ℂ) (b : Bool) (j : ℕ) (x : I) := flip b (ω j x)

lemma ell_burst (p : Dyadic ω) (w : I → ℂ) (b : Bool) (j : ℕ) :
    ell (w * burst ω b j) = ell w := by
  simp only [ell,energy,Pi.mul_apply,burst,norm_mul,flip_norm,p.unit,mul_one]

lemma slide [NeZero M] {ν : ℕ → I → ℂ} (p : Dyadic ω) (r : Dyadic ν)
    (hK : Bound S T K q) (hw : On S w) (hh : On T h)
    (i : ℕ) (b : Bool) :
    Cairn.read K w h (lane M ω) (lane M ν) 0 b ≤
      Cairn.read K w h (lane M ω) (lane M ν) i b + (2*(i:ℝ)/M)*(q*ell w*ell h) := by
  let f := fun j => hit K (w*burst ω b j) (h*burst ν b j)
  have hf (j : ℕ) : ‖f j‖ ≤ q*ell w*ell h := by
    have hb := hK _ _ (hw.mul (burst ω b j)) (hh.mul (burst ν b j))
    rw [ell_burst p,ell_burst r] at hb
    exact hb
  change ‖run M f 0‖ ≤ ‖run M f i‖ + _
  rw [add_comm]
  have he := run_bound (M:=M) hf i
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he le_rfl)


end
end Linnik2.Crag

end

/- CragOblique -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

theorem oblique [NeZero M] {ν : ℕ → I → ℂ}
    (p : Dyadic ω) (m' : Dyadic ν) (hK : Bound S T K q) (hq : 0 ≤ q)
    (hs : Mild S M (2^(n+1)) ω δ) (ht : Bright T M ν (r+η))
    (hl : 2*(↑(n+1:ℕ):ℝ)/M ≤ η) (hd : 0 ≤ δ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hb : Rate n δ r s) (hp : 0 ≤ s) (hw : On S w) (hh : On T h) :
    (Cairn.read K w h (lane M ω) (lane M ν) 0 false +
      Cairn.read K w h (lane M ω) (lane M ν) 0 true)/2 ≤ (s+δ+η)*(q*ell w*ell h) := by
  have h₀ := ht.ramp m' (add_le_add le_rfl hl)
  have h₁ : Frame S T K w h (lane M ω) (lane M ν) q δ r n :=
    ⟨hs.grid p,h₀.peaks m',hd,hr,hr',hw,hh,hK⟩
  refine h₁.gain hq (hs.mean p) (fun i hi b => (slide p m' hK hw hh i b).trans ?_) hb hp
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hq (ell_nn _)) (ell_nn _))
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ_of_le hi)) (by norm_num))
    (by positivity)).trans hl


end
end Linnik2.Crag

end

/- CragMirror -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

def stripe (M : ℕ) (ω : ℕ → I → ℂ) (x y : I) :=
  𝔼 j : Fin M, ω j.val x * conj (ω j.val y)

def glaze (M : ℕ) (ω : ℕ → I → ℂ) (a : ℂ) (K : I → I → ℂ) (x y : I) :=
  ((a * stripe M ω x y).re:ℂ) * K x y

lemma expose (K : I → I → ℂ) (w h : I → ℂ) (M : ℕ) (ω : ℕ → I → ℂ) (b : Bool) :
    tap K w h (lane M ω (0,b)) (lane M (dual ω) (0,b)) =
      ∑ x, ∑ y, flip b (stripe M ω x y) * K x y * w x * h y := by
  simp only [tap,hit,lane,zero_add,Pi.mul_apply,expect_sum_comm,stripe,dual]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases b <;> simp only [flip,↓reduceIte,Bool.false_eq_true,conj_avg,map_mul,expect_mul]
    <;> exact expect_congr rfl fun _ _ => by ring

lemma expose_pair (K : I → I → ℂ) (w h : I → ℂ) (M : ℕ) (ω : ℕ → I → ℂ) (a : ℂ) :
    2*hit (glaze M ω a K) w h =
      a*tap K w h (lane M ω (0,false)) (lane M (dual ω) (0,false)) +
      conj a*tap K w h (lane M ω (0,true)) (lane M (dual ω) (0,true)) := by
  have he (z : ℂ) : 2*(z.re:ℂ) = z + conj z := by
    apply Complex.ext <;> simp
    ring
  simp only [hit,glaze,expose,flip,↓reduceIte,Bool.false_eq_true,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [←mul_assoc,←mul_assoc,←mul_assoc,he,map_mul]
  ring


end
end Linnik2.Crag

end

/- CragGain -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

omit [Fintype I] in
lemma Bright.dual {s : ℝ} (ht : Bright T M ω s) :
    Bright T M (Crag.dual ω) s := by
  obtain ⟨a,ha,h⟩ := ht
  refine ⟨conj a,by simpa using ha,fun x hx => ?_⟩
  simp only [Crag.dual,←conj_avg,←map_mul,Complex.conj_re]
  exact h _ hx

structure Layer (S T : Set I) (M : ℕ) (ω : ℕ → I → ℂ) : Prop where
  span : 6000000 ≤ M
  phase : Dyadic ω
  left : Mild S M (2^150) ω 0.00000001
  right : Bright T M ω 0.68405

lemma Layer.contract [NeZero M] (p : Layer S T M ω) (hK : Bound S T K q)
    (hq : 0 ≤ q) (ha : ‖a‖ = 1) : Bound S T (glaze M ω a K) (0.684*q) := by
  intro w h hw hh
  have hl : 2*(↑(149+1:ℕ):ℝ)/(M:ℝ) ≤ 0.00005 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos M) : (0:ℝ) < M)).mpr
    have he : (6000000:ℝ) ≤ M := by exact_mod_cast p.span
    push_cast
    linarith only [he]
  have he : Bright T M (dual ω) (0.684+0.00005) := by
    rw [show (0.684:ℝ)+0.00005 = 0.68405 by norm_num]
    exact p.right.dual
  have ht := oblique p.phase p.phase.dual hK hq p.left he hl (by norm_num) (by norm_num)
    (by norm_num) nominal (by norm_num) hw hh
  have hv := norm_add_le (a*tap K w h (lane M ω (0,false)) (lane M (dual ω) (0,false)))
    (conj a*tap K w h (lane M ω (0,true)) (lane M (dual ω) (0,true)))
  rw [←expose_pair,norm_mul,Complex.norm_ofNat,norm_mul,ha,one_mul,norm_mul,RCLike.norm_conj,
    ha,one_mul] at hv
  unfold Cairn.read at ht
  linarith only [ht,hv,mul_nonneg (mul_nonneg hq (ell_nn w)) (ell_nn h)]


end
end Linnik2.Crag

end

/- RidgeRoots -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn ZMod
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

lemma char_pair [NeZero M] (i j : ℕ) (z : ZMod M) :
    stdAddChar z ^ i * conj (stdAddChar z) ^ j =
      stdAddChar (z*((i:ZMod M)-(j:ZMod M))) := by
  have he : conj (stdAddChar z) = stdAddChar (-z) := by
    rw [stdAddChar_apply,stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  rw [he,←AddChar.map_nsmul_eq_pow,←AddChar.map_nsmul_eq_pow,←AddChar.map_add_eq_mul,
    nsmul_eq_mul,nsmul_eq_mul]
  congr 1
  ring

lemma roots [NeZero M] {i j : ℕ} (hi : i < M) (hj : j < M) :
    (𝔼 z : ZMod M, stdAddChar z ^ i * conj (stdAddChar z) ^ j) =
      if i = j then (1:ℂ) else 0 := by
  have he : ((i:ZMod M) = (j:ZMod M)) ↔ i = j := by
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using
      congrArg ZMod.val h
  simp only [char_pair,expect_eq_sum_div_card,AddChar.sum_mulShift _ (isPrimitive_stdAddChar M),
    card_univ,ZMod.card,sub_eq_zero,he]
  split
  · exact div_self (by exact_mod_cast NeZero.ne M)
  exact zero_div _


end
end Linnik2.Crag

end

/- RidgeRadial -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn ZMod
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

lemma half_phase (z : ℂ) : 2*(z.re:ℂ) = z + conj z := by
  apply Complex.ext <;> simp
  ring

lemma even_mean {M : ℕ} [NeZero M] (z : ℂ) (hm : 2*n < M) :
    (𝔼 a : ZMod M, (2*((stdAddChar a*z).re:ℂ))^(2*n)) =
      (↑(‖z‖^2:ℝ):ℂ)^n * (Nat.centralBinom n:ℂ) := by
  simp only [half_phase,map_mul,add_pow,expect_sum_comm]
  have he (i : ℕ) (hi : i ∈ range (2*n+1)) :
      (𝔼 a : ZMod M, (stdAddChar a*z)^i * (conj (stdAddChar a)*conj z)^(2*n-i) *
          ((2*n).choose i:ℂ)) =
        (if i=2*n-i then (1:ℂ) else 0) * (z^i*(conj z)^(2*n-i)*((2*n).choose i:ℂ)) := by
    have hj := mem_range.mp hi
    rw [←roots (M:=M) (i:=i) (j:=2*n-i) (by omega) (by omega),expect_mul]
    exact expect_congr rfl fun _ _ => by rw [mul_pow,mul_pow]; ring
  rw [sum_congr rfl he,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · rw [show 2*n-n=n by omega,ite_eq_left rfl,one_mul,←mul_pow,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Nat.centralBinom_eq_two_mul_choose]
  intro i hi hn
  rw [ite_eq_right (by omega : i ≠ 2*n-i),zero_mul]


end
end Linnik2.Crag

end

/- RidgeRepeat -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn ZMod
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

def glazed (M : ℕ) (ω : ℕ → I → ℂ) (a : ℂ) (K : I → I → ℂ) (n : ℕ) (x y : I) :=
  ((a * stripe M ω x y).re:ℂ)^n * K x y

def radial (M : ℕ) (ω : ℕ → I → ℂ) (K : I → I → ℂ) (n : ℕ) (x y : I) :=
  (↑(‖stripe M ω x y‖^2:ℝ):ℂ)^n * K x y

lemma Layer.repeat [NeZero M] (p : Layer S T M ω) (hK : Bound S T K q)
    (hq : 0 ≤ q) (ha : ‖a‖ = 1) (n : ℕ) :
    Bound S T (glazed M ω a K n) (0.684^n*q) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,show glazed M ω a K 0 = K from
      funext fun x => funext fun y => by rw [glazed,pow_zero,one_mul] ]
    exact hK
  | succ n ih =>
    rw [show glazed M ω a K (n+1) = glaze M ω a (glazed M ω a K n) from
      funext fun x => funext fun y => by rw [glazed,pow_succ',mul_assoc];rfl,
      pow_succ',mul_assoc]
    exact p.contract ih (by positivity) ha

lemma radial_eq {R : ℕ} [NeZero R] (hr : 2*n < R) (M : ℕ) (ω : ℕ → I → ℂ)
    (K : I → I → ℂ) (w h : I → ℂ) :
    hit (radial M ω K n) w h*(Nat.centralBinom n:ℂ) =
      (2:ℂ)^(2*n)*(𝔼 a : ZMod R, hit (glazed M ω (stdAddChar a) K (2*n)) w h) := by
  simp only [hit,radial,glazed,sum_mul,expect_sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have he := even_mean (stripe M ω x y) hr
  simp only [mul_pow,←mul_expect] at he
  rw [←expect_mul,←expect_mul,←expect_mul]
  linear_combination (norm := ring) -(K x y*w x*h y)*he


end
end Linnik2.Crag

end

/- RidgeEstimate -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn ZMod
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

theorem Layer.squared [NeZero M] (p : Layer S T M ω) (hK : Bound S T K q)
    (hq : 0 ≤ q) (n : ℕ) :
    Bound S T (radial M ω K n) ((2*(n:ℝ)+1)*0.467856^n*q) := by
  intro w h hw hh
  let R := 2*n+1
  have hr : 2*n < R := Nat.lt_succ_self _
  let : NeZero R := ⟨by omega⟩
  have ha : ‖𝔼 a : ZMod R, hit (glazed M ω (stdAddChar a) K (2*n)) w h‖ ≤
      0.684^(2*n)*q*ell w*ell h := by
    refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun a _ => ?_)
    exact p.repeat hK hq (by simp [stdAddChar_apply]) _ w h hw hh
  have hb : (4:ℝ)^n ≤ (2*n+1)*(Nat.centralBinom n:ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.centralBinom_pos n) :
    (0:ℝ) < Nat.centralBinom n)
  rw [←Complex.norm_natCast,←norm_mul,radial_eq hr,norm_mul,norm_pow,Complex.norm_ofNat,
    Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
  rw [pow_mul,pow_mul,show (2:ℝ)^2 = 4 by norm_num,show (0.684:ℝ)^2 = 0.467856 by norm_num]
  have he : 0 ≤ 0.467856^n*q*ell w*ell h :=
    mul_nonneg (mul_nonneg (by positivity) (ell_nn _)) (ell_nn _)
  exact (mul_le_mul_of_nonneg_right hb he).trans_eq (by ring)


end
end Linnik2.Crag

end

/- LadderBessel -/
section
namespace Linnik2.Ladder
open Finset
noncomputable section

open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*}

lemma squaredNorm (s : Finset ι) (v : ι → E) (p : ℝ) (hv : ∀ i, ‖v i‖ ≤ p)
    (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i • v i‖^2 ≤ p^2 * ∑ i ∈ s, ‖z i‖^2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),sum_inner,map_sum,mul_sum]
  refine sum_le_sum ?_
  intro i hi
  rw [inner_sum, sum_eq_single_of_mem i hi]
  · rw [inner_self_eq_norm_sq,norm_smul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv i) _) (sq_nonneg _)
  intro j _ hji
  rw [inner_smul_left,inner_smul_right,ho i j (Ne.symm hji),mul_zero,mul_zero]

lemma bessel (s : Finset ι) (v : ι → E) (p : ℝ) (hv : ∀ i, ‖v i‖ ≤ p)
    (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0) (L : E →ₗ[ℂ] ℂ)
    (q : ℝ) (hb : ∀ x, ‖L x‖ ≤ q*‖x‖) :
    (∑ i ∈ s, ‖L (v i)‖^2) ≤ p^2 * q^2 := by
  let x := ∑ i ∈ s, conj (L (v i)) • v i
  let d := ∑ i ∈ s, ‖L (v i)‖^2
  have hn : 0 ≤ d := sum_nonneg fun _ _ => sq_nonneg _
  have hx : ‖x‖^2 ≤ p^2*d := by
    simpa [x,d] using squaredNorm s v p hv ho (fun i => conj (L (v i)))
  have he : L x = (d:ℂ) := by
    simp only [x,d,map_sum,map_smul,smul_eq_mul,Complex.conj_mul',Complex.ofReal_sum,
      Complex.ofReal_pow]
  have aux : d^2 ≤ p^2*q^2*d := calc
    _ = ‖L x‖ ^ 2 := by rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    _ ≤ (q*‖x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (hb x) _
    _ ≤ _ := by rw [mul_pow]; nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg q)]
  change d ≤ _
  rcases hn.eq_or_lt with h|h
  · rw [← h]; positivity
  rw [sq d] at aux
  exact le_of_mul_le_mul_right aux h

lemma phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u*z = ↑‖z‖ := by
  by_cases e : z = 0
  · exact ⟨1, by simp, by simp [e]⟩
  exact ⟨↑‖z‖ / z, by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    div_self (norm_ne_zero_iff.mpr e)], div_mul_cancel₀ _ e⟩


end
end Linnik2.Ladder

end

/- RidgeAngles -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn ZMod
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

theorem angles :
    ∃ E : Finset ℂ, E.Nonempty ∧ (∀ a ∈ E, ‖a‖ = 1) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → 0.6841 ≤ ‖z‖ → ∃ a ∈ E, 0.68405 ≤ (a*z).re := by
  let K := Metric.closedBall (0:ℂ) 1 ∩ {z | 0.6841 ≤ ‖z‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  let A := {a : ℂ // ‖a‖ = 1}
  let U (a : A) := {z : ℂ | 0.68405 < (a.val*z).re}
  have ho (a : A) : IsOpen (U a) := isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_const.mul continuous_id))
  have hc : K ⊆ ⋃ a, U a := by
    intro z hz
    obtain ⟨a,ha,he⟩ := Ladder.phase z
    refine Set.mem_iUnion.mpr ⟨⟨a,ha⟩,?_⟩
    change 0.68405 < (a*z).re
    rw [he,Complex.ofReal_re]
    exact lt_of_lt_of_le (by norm_num : (0.68405:ℝ)<0.6841) hz.2
  obtain ⟨E,hE⟩ := hk.elim_finite_subcover U ho hc
  refine ⟨insert 1 (E.image Subtype.val),insert_nonempty ..,?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact norm_one
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha
    exact t.property
  intro z hz hl
  obtain ⟨a,ha,hz'⟩ := Set.mem_iUnion₂.mp (hE (a:=z)
    ⟨by rwa [Metric.mem_closedBall,dist_zero_right],hl⟩)
  exact ⟨a.val,mem_insert_of_mem (mem_image_of_mem _ ha),le_of_lt hz'⟩


end
end Linnik2.Crag

end

/- RidgeSplit -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn ZMod
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

def chunk (f : I → ℂ) (a : ℂ) (h : I → ℂ) : I → ℂ :=
  fun i => if f i = a then h i else 0

lemma chunk_le (f : I → ℂ) (a : ℂ) (h : I → ℂ) :
    ell (chunk f a h) ≤ ell h := by
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun i _ => ?_
  unfold chunk
  split
  · exact le_rfl
  simp

lemma split_hit {E : Finset ℂ} {f : I → ℂ} (he : ∀ i, f i ∈ E)
    (K : I → I → ℂ) (w h : I → ℂ) :
    hit K w h = ∑ a ∈ E, hit K w (chunk f a h) := by
  unfold hit
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [←mul_sum]
  simp only [chunk,sum_ite_eq,ite_eq_left (he j)]

lemma cover {E : Finset ℂ} {U : ℂ → Set I} (he : E.Nonempty)
    (hc : ∀ i ∈ T, ∃ a ∈ E, i ∈ U a)
    (hb : ∀ a ∈ E, Bound S (U a) K q) (hq : 0 ≤ q) :
    Bound S T K (E.card*q) := by
  have hh (i : I) : ∃ a ∈ E, i ∈ T → i ∈ U a := by
    by_cases hi : i ∈ T
    · obtain ⟨a,ha,h⟩ := hc i hi
      exact ⟨a,ha,fun _ => h⟩
    obtain ⟨a,ha⟩ := he
    exact ⟨a,ha,fun ht => (hi ht).elim⟩
  choose f hf hg using hh
  intro w h hw ht
  rw [split_hit hf]
  refine (norm_sum_le _ _).trans ?_
  have ha (a : ℂ) (he' : a ∈ E) : ‖hit K w (chunk f a h)‖ ≤ q*ell w*ell h := by
    have hh' : On (U a) (chunk f a h) := by
      intro i hi
      unfold chunk at hi
      split at hi
      · subst a
        exact hg i (ht _ hi)
      exact (hi rfl).elim
    exact (hb a he' _ _ hw hh').trans (mul_le_mul_of_nonneg_left
      (chunk_le ..) (mul_nonneg hq (ell_nn _)))
  refine (sum_le_sum ha).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring


end
end Linnik2.Crag

end

/- RidgeRate -/
section
namespace Linnik2.Crag
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {n m t k : ℕ}
variable {w h u v : I → ℂ} {K L : I → I → ℂ} {S T : Set I} {a b : ℂ}

open Cairn ZMod
open Ladder (vertices Idx)
variable {M : ℕ} {ω : ℕ → I → ℂ} {f : ℕ → ℂ}

lemma radial_loss (n : ℕ) :
    (2*(n:ℝ)+1)*0.467856^n ≤ 8000*0.468^n := by
  have h : 2*(n:ℝ)+1 ≤ 8000*((1:ℝ)+0.00025)^n := by
    linarith only [one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 0.00025) n]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
    (by norm_num)

def High (M : ℕ) (ω : ℕ → I → ℂ) : Set I :=
  {i | 0.6841 ≤ ‖𝔼 j : Fin M, ω j.val i‖}

lemma high_cost [NeZero M] {E : Finset ℂ}
    (he : E.Nonempty) (ha : ∀ a ∈ E, ‖a‖ = 1)
    (hc : ∀ z : ℂ, ‖z‖ ≤ 1 → 0.6841 ≤ ‖z‖ → ∃ a ∈ E, 0.68405 ≤ (a*z).re)
    (hl : 6000000 ≤ M) (p : Dyadic ω) (hs : Mild S M (2^150) ω 0.00000001)
    (hK : Bound S (High M ω) K q) (hq : 0 ≤ q) (n : ℕ) :
    Bound S (High M ω) (radial M ω K n) ((E.card*8000)*0.468^n*q) := by
  let U (a : ℂ) := {i ∈ High M ω | 0.68405 ≤ (a*(𝔼 j : Fin M, ω j.val i)).re}
  rw [mul_assoc (E.card:ℝ),mul_assoc (E.card:ℝ)]
  apply cover (U:=U) he _ _ (by positivity)
  · intro i hi
    have ht : ‖𝔼 j : Fin M, ω j.val i‖ ≤ 1 :=
      (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun j _ => (p.unit ..).le)
    obtain ⟨a,h₁,h₂⟩ := hc _ ht hi
    exact ⟨a,h₁,hi,h₂⟩
  intro a h₁
  have hm : Layer S (U a) M ω := ⟨hl,p,hs,a,ha _ h₁,fun _ hx => hx.2⟩
  have hu : Bound S (U a) K q := fun w h hw hh =>
    hK w h hw (fun i hi => (hh i hi).1)
  exact (hm.squared hu hq n).le (mul_le_mul_of_nonneg_right (radial_loss n) hq)


end
end Linnik2.Crag

end

/- MesaWave -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

def wave (w : ZMod X → ℂ) (x : ZMod X) := ∑ y, w y * stdAddChar (y*x)

lemma wave_bound (w : ZMod X → ℂ) : (𝔼 x, ‖wave w x‖^2) ≤ energy w := by
  have h : Spaced univ (fun a x : ZMod X => stdAddChar (a*x)) 0 := by
    refine ⟨fun _ _ _ => by simp [stdAddChar_apply],?_⟩
    intro a _ b _ hn
    simp only [←Spectral.char_neg,←AddChar.map_add_eq_mul,←sub_eq_add_neg,←sub_mul,
      mul_comm (a-b),expect_eq_sum_div_card,AddChar.sum_mulShift _ (isPrimitive_stdAddChar X),
      ite_eq_right (sub_ne_zero.mpr hn),Nat.cast_zero,zero_div,norm_zero,le_refl]
  simpa only [wave,energy,zero_mul,add_zero,one_mul] using h.budget le_rfl w

lemma wave_cs (w h : ZMod X → ℂ) :
    (𝔼 x, ‖wave w x‖ * ‖wave h (-x)‖) ≤ ell w * ell h := by
  apply le_of_sq_le_sq _ (mul_nonneg (ell_nn _) (ell_nn _))
  rw [mul_pow,ell_sq,ell_sq]
  refine (expect_mul_sq_le_sq_mul_sq univ (fun x => ‖wave w x‖) (fun x => ‖wave h (-x)‖)).trans ?_
  refine mul_le_mul (wave_bound w) ?_ (expect_nonneg fun _ _ => sq_nonneg _) (energy_nn w)
  exact le_trans (le_of_eq (Fintype.expect_equiv (Equiv.neg _) _ (fun x => ‖wave h x‖^2)
    (fun _ => rfl))) (wave_bound h)


end
end Linnik2.Mesa

end

/- MesaKernel -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

def kernel (f : ZMod X → ℝ) (x y : ZMod X) := coeff f (x-y)

lemma kernels (f : ZMod X → ℝ) (w h : ZMod X → ℂ) :
    hit (kernel f) w h = 𝔼 i, (f i:ℂ) * wave w i * wave h (-i) := by
  have he (i : ZMod X) : coeff f i = 𝔼 x, (f x : ℂ)*stdAddChar (i*x) := by
    rw [coeff,expect_eq_sum_div_card,card_univ,ZMod.card]
  rw [hit]
  simp only [kernel,he,expect_mul]
  conv_rhs =>
    arg 2
    ext i
    rw [wave,wave,mul_sum (a:=(f i:ℂ)),sum_mul]
    simp only [mul_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [expect_sum_comm]
  refine sum_congr rfl fun y _ => expect_congr rfl fun i _ => ?_
  rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,mul_neg]
  ring

lemma base (hf : ∀ x, |f x| ≤ 1) : Bound S T (kernel f) 1 := by
  intro w h _ _
  rw [one_mul,kernels]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans
    (le_trans (expect_le_expect fun x _ => ?_) (wave_cs w h))
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (hf x)) (norm_nonneg _)

lemma as_hit (f g : ZMod X → ℝ) (w : ZMod X → ℂ) :
    report w (f*g) = hit (kernel f) (fun i => conj (w i)) (coeff g) := by
  simp only [report,Orbit.coeff_mul,hit,kernel,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring


end
end Linnik2.Mesa

end

/- MesaPhase -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

def echo (X : ℕ) [NeZero X] (j : ℕ) (x : ZMod X) :=
  stdAddChar (-(x*2^(j+1)))

lemma echo_steps (X : ℕ) [NeZero X] : Dyadic (echo X) where
  unit j x := by simp [echo,stdAddChar_apply]
  step j x := by
    rw [echo,echo,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,pow_succ (2:ZMod X) (j+1)]
    push_cast
    congr 1
    ring

lemma echo_at (x : ZMod X) (l : ℕ) :
    symb (ray X 1 l) x = 𝔼 j : Fin (span 1 X), echo X j.val x ^ l := by
  rw [symb,expect_eq_sum_div_card,card_univ]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [echo,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ray,one_mul]
  push_cast
  congr 1
  ring

lemma echo_stripe (x y : ZMod X) :
    stripe (span 1 X) (echo X) x y = symb (ray X 1 1) (x-y) := by
  rw [echo_at,stripe]
  refine expect_congr rfl fun j _ => ?_
  rw [pow_one,echo,echo,echo,←char_neg,←AddChar.map_add_eq_mul]
  congr 1
  ring

lemma echo_quiet (hs : ∀ x ∈ S, Quiet 1 H δ x) :
    Mild S (span 1 X) H (echo X) δ := by
  intro x hx l hl
  rw [←echo_at]
  exact hs _ hx l hl


end
end Linnik2.Mesa

end

/- MesaShort -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

lemma spread {m M d : ℕ} [NeZero M] [NeZero m] {f : ℕ → ℂ}
    (hf : ∀ j, ‖f j‖ ≤ 1) (hm : m*d ≤ M) (hδ : 0 ≤ δ)
    (he : ∀ i : Fin d, ‖𝔼 j : Fin m, f (i.val+d*j.val)‖ ≤ δ)
    (hr : ↑(M-m*d:ℕ) ≤ η*(M:ℝ)) : ‖𝔼 j : Fin M, f j.val‖ ≤ δ+η := by
  have h (i : Fin d) : ‖∑ j : Fin m, f (i.val+d*j.val)‖ ≤ δ*m := by
    have hl := he i
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,norm_div,Complex.norm_natCast] at hl
    exact (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos m))).mp hl
  have ht : (∑ j ∈ range (m*d), f j) = ∑ i : Fin d, ∑ j : Fin m, f (i.val+d*j.val) := by
    rw [←Fin.sum_univ_eq_sum_range,sum_comm,←Fintype.sum_prod_type']
    exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Fin.sum_univ_eq_sum_range f,
    norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos M))]
  have h₁ := (norm_sum_le _ _).trans (sum_le_sum fun a (_ : a ∈ univ) => h a)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  have h₂ := (norm_sum_le _ _).trans (sum_le_sum fun j (_ : j ∈ range (M-m*d)) => hf (m*d+j))
  rw [sum_const,card_range,nsmul_eq_mul,mul_one] at h₂
  have hv := sum_range_add f (m*d) (M-m*d)
  rw [Nat.add_sub_of_le hm,ht] at hv
  rw [hv]
  refine (norm_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  have hb : (m:ℝ)*d ≤ M := by exact_mod_cast hm
  linarith only [hr,mul_le_mul_of_nonneg_left hb hδ]


end
end Linnik2.Mesa

end

/- MesaStride -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

def Low (X d : ℕ) [NeZero X] : Set (ZMod X) :=
  {x | Quiet d (2^(150+d)) 0.000000005 x}

lemma stride_mild [NeZero (span d X)] [NeZero (span 1 X)] (hd : 0 < d)
    (hl : 200000000*d ≤ span 1 X) : Mild (Low X d) (span 1 X) (2^150) (echo X) 0.00000001 := by
  intro x hx l hh
  have ht := stride_compare zero_lt_one hd X
  rw [one_mul] at ht
  rw [show (0.00000001:ℝ) = 0.000000005+0.000000005 by norm_num]
  refine spread (f:=fun j => echo X j x ^ l) (fun j => ?_) ht.1 (by norm_num) (fun i => ?_) ?_
  · rw [norm_pow,(echo_steps X).unit,one_pow]
  · have hp := mem_Icc.mp hh
    have hu : l*2^i.val ∈ Icc 1 ((2:ℕ)^(150+d)) := by
      rw [pow_add]
      exact mem_Icc.mpr ⟨one_le_mul_of_one_le_of_one_le hp.1 (one_le_pow₀ (by decide)),
        Nat.mul_le_mul hp.2 (Nat.pow_le_pow_right (by decide) i.isLt.le)⟩
    refine le_trans (le_of_eq (congrArg norm ?_)) (hx (l*2^i.val) hu)
    rw [symb,expect_eq_sum_div_card,card_univ]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [echo,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ray]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_one]
    congr 1
    ring
  have hr : (200000000:ℝ)*d ≤ span 1 X := by exact_mod_cast hl
  have hs : (↑(span 1 X-span d X*d:ℕ):ℝ) ≤ d := by exact_mod_cast ht.2
  linarith only [hr,hs]


end
end Linnik2.Mesa

end

/- MesaBudget -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

def strong (X : ℕ) [NeZero X] := High (span 1 X) (echo X)

lemma strong_iff (x : ZMod X) :
    x ∈ strong X ↔ 0.6841 ≤ ‖symb (ray X 1 1) x‖ := by
  simp only [strong,High,Set.mem_ofPred_eq,echo_at,pow_one]

def cost (d : ℕ) (f : ZMod X → ℝ) (B : ℝ) :=
  ∀ j : ℕ, Bound (Low X d) (strong X) (radial (span 1 X) (echo X) (kernel f) j)
    (B*0.468^j)

theorem universal :
    ∃ C : ℝ, 0 < C ∧ ∀ (X d : ℕ) [NeZero X] [NeZero (span d X)] [NeZero (span 1 X)],
    0 < d → 200000000*d ≤ span 1 X → ∀ f : ZMod X → ℝ, (∀ x, |f x| ≤ 1) → cost d f C := by
  obtain ⟨E,he,ha,hc⟩ := angles
  refine ⟨E.card*8000,by have := card_pos.mpr he;positivity,?_⟩
  intro X d _ _ _ hd hl f hf j
  have hm : 6000000 ≤ span 1 X := by omega
  have ht := high_cost he ha hc hm (echo_steps X) (stride_mild hd hl)
    (base hf) zero_le_one j
  rw [mul_one] at ht
  exact ht

lemma cost.direct (hf : cost d f A) :
    Bound (Low X d) (strong X) (kernel f) A := by
  have h := hf 0
  rw [pow_zero,mul_one,show radial (span 1 X) (echo X) (kernel f) 0 = kernel f from
    funext fun x => funext fun y => by rw [radial,pow_zero,one_mul] ] at h
  exact h


end
end Linnik2.Mesa

end

/- MesaSteps -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

def doubleStep (f : ZMod X → ℝ) :=
  shift (ray X 1 1) (shift (-ray X 1 1) f)

def intensity (X : ℕ) [NeZero X] := amp (ray X 1 1)

lemma coeff_double (f : ZMod X → ℝ) (y : ZMod X) :
    coeff (doubleStep f) y = (intensity X y:ℂ)*coeff f y := by
  rw [doubleStep,coeff_shift,coeff_shift,symb_neg,←mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  rfl

lemma cost.step (hf : cost d f A) : cost d (doubleStep f) (A*0.468) := by
  intro j
  have he : radial (span 1 X) (echo X) (kernel (doubleStep f)) j =
      radial (span 1 X) (echo X) (kernel f) (j+1) := by
    funext x y
    rw [radial,kernel,coeff_double,radial,kernel,echo_stripe,pow_succ _ j,mul_assoc]
    rfl
  rw [he,mul_assoc,←pow_succ']
  exact hf _

lemma cost.sub (hf : cost d f A) (hg : cost d g B) : cost d (f-g) (A+B) := by
  intro j w h hw hh
  have he : hit (radial (span 1 X) (echo X) (kernel (f-g)) j) w h =
      hit (radial (span 1 X) (echo X) (kernel f) j) w h -
      hit (radial (span 1 X) (echo X) (kernel g) j) w h := by
    simp only [hit,radial,kernel,coeff_sub,mul_sub,sub_mul,sum_sub_distrib]
  rw [he,add_mul,add_mul,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (hf j w h hw hh) (hg j w h hw hh))


end
end Linnik2.Mesa

end

/- SpireCode -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

inductive ScreenOp
  | unchanged
  | move
  | diff (p q : ScreenOp)
  | seq (p q : ScreenOp)

namespace ScreenOp

def poly : ScreenOp → ℝ → ℝ
  | unchanged, _ => 1
  | move, x => x
  | diff p q, x => p.poly x - q.poly x
  | seq p q, x => p.poly x * q.poly x

def expense : ScreenOp → ℝ → ℝ
  | unchanged, _ => 1
  | move, x => x
  | diff p q, x => p.expense x + q.expense x
  | seq p q, x => p.expense x * q.expense x

def act : ScreenOp → (ZMod X → ℝ) → (ZMod X → ℝ)
  | unchanged, f => f
  | move, f => doubleStep f
  | diff p q, f => p.act f - q.act f
  | seq p q, f => p.act (q.act f)

lemma expense_pos (p : ScreenOp) (hr : 0 < r) : 0 < p.expense r := by
  induction p with
  | unchanged => exact zero_lt_one
  | move => exact hr
  | diff p q hp hq => exact add_pos hp hq
  | seq p q hp hq => exact mul_pos hp hq

lemma cut_cost (p : ScreenOp) (hf : cost d f A) :
    cost d (p.act f) (A*p.expense 0.468) := by
  induction p generalizing f A with
  | unchanged => simpa only [act,expense,mul_one]
  | move => exact hf.step
  | diff p q hp hq =>
    rw [expense,mul_add]
    exact (hp hf).sub (hq hf)
  | seq p q hp hq =>
    rw [expense,mul_comm (p.expense _),←mul_assoc]
    exact hp (hq hf)

end ScreenOp


end
end Linnik2.Mesa

end

/- SpireLaws -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

namespace ScreenOp

lemma spectral (p : ScreenOp) (f : ZMod X → ℝ) (y : ZMod X) :
    coeff (p.act f) y = (p.poly (intensity X y):ℂ)*coeff f y := by
  induction p generalizing f with
  | unchanged => simp [act,poly]
  | move => exact coeff_double f y
  | diff p q hp hq =>
    rw [act,poly,coeff_sub,hp,hq,Complex.ofReal_sub,sub_mul]
  | seq p q hp hq =>
    rw [act,poly,hp,hq,Complex.ofReal_mul,mul_assoc]

omit [NeZero X] in
lemma commutes (p : ScreenOp) (f : ZMod X → ℝ) (a : I → ZMod X) :
    p.act (shift a f) = shift a (p.act f) := by
  induction p generalizing f with
  | unchanged => rfl
  | move =>
    rw [act,act,doubleStep,doubleStep,shift_cross _ a,shift_cross _ a]
  | diff p q hp hq => rw [act,act,hp,hq,map_sub]
  | seq p q hp hq => rw [act,act,hq,hp]

omit [NeZero X] in
lemma sup [NeZero (span 1 X)] (p : ScreenOp) (hf : f ∈ Cube (ZMod X) R) :
    p.act f ∈ Cube (ZMod X) (R*p.expense 1) := by
  induction p generalizing f R with
  | unchanged => simpa only [act,expense,mul_one]
  | move =>
    rw [expense,mul_one,act]
    exact cube_shift _ (cube_shift _ hf)
  | diff p q hp hq =>
    rw [expense,mul_add]
    exact cube.mpr fun x => (abs_sub _ _).trans (add_le_add (cube.mp (hp hf) x) (cube.mp (hq hf) x))
  | seq p q hp hq =>
    rw [expense,mul_comm (p.expense _),←mul_assoc]
    exact hp (hq hf)

end ScreenOp


end
end Linnik2.Mesa

end

/- LadderMatrix -/
section
namespace Linnik2.Ladder
open Finset
noncomputable section

open scoped InnerProductSpace ComplexConjugate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

structure Matrix (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (p q : ℝ) where
  v : Idx → E
  hv : ∀ i, ‖v i‖ ≤ p
  ho : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0
  L : F →ₗ[ℂ] E →ₗ[ℂ] ℂ
  hb : ∀ x y, ‖L x y‖ ≤ q*‖x‖*‖y‖

namespace Matrix
variable {p q A B : ℝ} (M : Matrix E F p q)

def col (x : F) (a : Idx) : ℝ := ‖M.L x (M.v a)‖

lemma size (n : ℕ) (x : F) (hx : ‖x‖^2 ≤ A) :
    ∑ a ∈ vertices n, M.col x a ^2 ≤ (p*q)^2 * A := by
  refine le_trans (bessel (vertices n) M.v p M.hv M.ho (M.L x) (q*‖x‖) (M.hb x)) ?_
  rw [mul_pow,mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

lemma near (n : ℕ) (x y : F) (hx : ‖x‖^2 ≤ A) (hy : ‖y‖^2 ≤ A)
    (hxy : B ≤ ‖⟪x,y⟫_ℂ‖) :
    ∑ a ∈ vertices n, (M.col x a - M.col y a)^2 ≤ (p*q)^2 * (2*(A-B)) := by
  obtain ⟨u,hu,he⟩ := phase ⟪x,y⟫_ℂ
  have hd : ‖x - u • y‖^2 ≤ 2*(A-B) := by
    rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,he,norm_smul,hu]
    change ‖x‖^2 - 2 * (↑‖⟪x,y⟫_ℂ‖ : ℂ).re + _ ≤ _
    rw [Complex.ofReal_re]
    linarith only [hx,hy,hxy]
  refine le_trans ?_ (M.size n _ hd)
  refine sum_le_sum ?_
  intro i _
  simp only [col,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  have h := abs_norm_sub_norm_le (M.L x (M.v i)) (u * M.L y (M.v i))
  rw [norm_mul,hu,one_mul] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
end Matrix


end
end Linnik2.Ladder

end

/- LadderPacket -/
section
namespace Linnik2.Ladder
open Finset
noncomputable section

open scoped InnerProductSpace ComplexConjugate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

structure Packet (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A B : ℝ) where
  u : Idx → F
  size : ∀ i, ‖u i‖^2 ≤ A
  rung : ∀ i, B ≤ ‖⟪u (i,false),u (i,true)⟫_ℂ‖
  side : ∀ i b, B ≤ ‖⟪u (i,b),u (i+1,b)⟫_ℂ‖

namespace Matrix
variable {p q A B s : ℝ} (M : Matrix E F p q) (f : Packet F A B)

def Diag (s : ℝ) := ∀ i, 2*s^2 ≤
    (M.col (f.u (i,false)) (i,false))^2 + (M.col (f.u (i,true)) (i,true))^2

def test (d : M.Diag f s) (n : ℕ) : Test n ((p*q)^2*A) ((p*q)^2*B) s where
  x a i := M.col (f.u (i,false)) a
  y a i := M.col (f.u (i,true)) a
  diag i _ := d i
  mass i _ := by
    rw [sum_add_distrib]
    linarith only [M.size n _ (f.size (i,false)),M.size n _ (f.size (i,true))]
  rung i _ := by
    apply le_trans (M.near n _ _ (f.size _) (f.size _) (f.rung i))
    exact le_of_eq (by ring)
  sides i _ := by
    rw [sum_add_distrib]
    linarith only [M.near n _ _ (f.size _) (f.size _) (f.side i false),
      M.near n _ _ (f.size _) (f.size _) (f.side i true)]

theorem bound (d : M.Diag f s) : s^2 ≤ 1.124*(A-0.54*B)*(p*q)^2 := by
  have z := cap (fun n => ⟨M.test f d n⟩)
  exact z.trans_eq (by ring)

theorem avg (g : ℂ) (d : ∀ i, 2*‖g‖ ≤ M.col (f.u (i,false)) (i,false)
    + M.col (f.u (i,true)) (i,true)) :
    ‖g‖^2 ≤ 1.124*(A-0.54*B)*(p*q)^2 := by
  apply M.bound f
  intro i
  have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (norm_nonneg _)) (d i) 2
  linarith only [h,sq_nonneg
    (M.col (f.u (i,false)) (i,false) - M.col (f.u (i,true)) (i,true))]
end Matrix


end
end Linnik2.Ladder

end

/- LadderOrbit -/
section
namespace Linnik2.Ladder
open Finset
noncomputable section

open scoped InnerProductSpace ComplexConjugate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Gram data for a family of translates and their means, at threshold r.
Both positive and negative translates are indexed by i, with sign in Bool. -/
structure Orbit (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (d t r : ℝ) where
  v : Idx → F
  m : Idx → F
  hv : ∀ i, ‖v i‖^2 ≤ d
  hm : ∀ i, ‖m i‖^2 = t
  proj : ∀ i j, ⟪v i,m j⟫_ℂ = ⟪m i,m j⟫_ℂ
  large : r^2*d ≤ t
  rung : ∀ i, r*d ≤ ‖⟪v (i,false),v (i,true)⟫_ℂ‖
  side : ∀ i b, r*d ≤ ‖⟪v (i,b),v (i+1,b)⟫_ℂ‖

namespace Orbit
variable {d t r : ℝ} (f : Orbit F d t r)

lemma cov (i j : Idx) :
    ⟪f.v i - f.m i,f.v j - f.m j⟫_ℂ = ⟪f.v i,f.v j⟫_ℂ - ⟪f.m i,f.m j⟫_ℂ := by
  have h : ⟪f.m i,f.v j⟫_ℂ = ⟪f.m i,f.m j⟫_ℂ := by
    rw [←inner_conj_symm,f.proj,inner_conj_symm]
  rw [inner_sub_left,inner_sub_right,inner_sub_right,f.proj,h]
  ring

lemma center (i j : Idx) (p : r*d ≤ ‖⟪f.v i,f.v j⟫_ℂ‖) :
    r*d-t ≤ ‖⟪f.v i-f.m i,f.v j-f.m j⟫_ℂ‖ := by
  rw [f.cov]
  have s : ‖⟪f.m i,f.m j⟫_ℂ‖ ≤ t := calc
    _ ≤ ‖f.m i‖ * ‖f.m j‖ := norm_inner_le_norm _ _
    _ ≤ t := by linarith only [f.hm i,f.hm j,sq_nonneg (‖f.m i‖-‖f.m j‖)]
  linarith only [p,s,norm_sub_norm_le ⟪f.v i,f.v j⟫_ℂ ⟪f.m i,f.m j⟫_ℂ]

def packet : Packet F (d-t) (r*d-t) where
  u i := f.v i - f.m i
  size i := by
    rw [norm_sub_sq (𝕜:=ℂ),f.proj,inner_self_eq_norm_sq]
    linarith only [f.hv i,f.hm i]
  rung i := f.center _ _ (f.rung i)
  side i b := f.center _ _ (f.side i b)

end Orbit

def gain (r : ℝ) := 1.124*(1-0.46*r^2-0.54*r)

theorem estimate {p q d t r : ℝ} (M : Matrix E F p q) (f : Orbit F d t r)
    (g : ℂ) (diag : ∀ i, 2*‖g‖ ≤ M.col (f.v (i,false)) (i,false)
      + M.col (f.v (i,true)) (i,true)) (zero : ∀ i, M.L (f.m i) (M.v i) = 0) :
    ‖g‖^2 ≤ gain r * d * (p*q)^2 := by
  have he (i : Idx) : M.col (f.packet.u i) i = M.col (f.v i) i := by
    simp only [Matrix.col,Orbit.packet,map_sub,LinearMap.sub_apply,zero,sub_zero]
  apply le_trans (M.avg f.packet g fun i => by rw [he,he]; exact diag i)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold gain
  linarith only [f.large]


end
end Linnik2.Ladder

end

/- LadderIteration -/
section
namespace Linnik2.Ladder
open Finset
noncomputable section

open scoped InnerProductSpace ComplexConjugate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {W H : Type*} [NormedAddCommGroup W] [NormedAddCommGroup H]
  {G : Type*}

def Bound (C : W → H → ℂ) (q : ℝ) : Prop :=
  ∀ w h, ‖C w h‖ ≤ q*‖h‖*‖w‖

/-- Lifting hypotheses for a repeated average acting on the third variable
of a trilinear form. Here E,F are Hilbert spaces of translated vectors. -/
structure Scheme (E F W H G : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup W]
    [NormedAddCommGroup H] (T : G → G) (C : G → W → H → ℂ) (r : ℝ) where
  v : W → Idx → E
  hv : ∀ w i, ‖v w i‖ ≤ ‖w‖
  ho : ∀ w i j, i ≠ j → ⟪v w i,v w j⟫_ℂ = 0
  t : H → ℝ
  orbit : ∀ h, Orbit F (‖h‖^2) (t h) r
  L : G → F →ₗ[ℂ] E →ₗ[ℂ] ℂ
  lift : ∀ g q, Bound (C g) q → ∀ x y, ‖L g x y‖ ≤ q*‖x‖*‖y‖
  diag : ∀ g w h i, 2*‖C (T g) w h‖ ≤
    ‖L g ((orbit h).v (i,false)) (v w (i,false))‖ +
    ‖L g ((orbit h).v (i,true)) (v w (i,true))‖
  zero : ∀ g w h i, L g ((orbit h).m i) (v w i) = 0

namespace Scheme
variable {r s q : ℝ} {T : G → G} {C : G → W → H → ℂ}
  (a : Scheme E F W H G T C r)

include a in
theorem step (g : G) (hq : 0 ≤ q) (b : Bound (C g) q) (hs : 0 ≤ s)
    (d : gain r ≤ s^2) : Bound (C (T g)) (s*q) := by
  intro w h
  let M : Matrix E F ‖w‖ q := ⟨a.v w,a.hv w,a.ho w,a.L g,a.lift g q b⟩
  have z := estimate M (a.orbit h) (C (T g) w h) (a.diag g w h) (a.zero g w h)
  apply le_of_sq_le_sq _ (by positivity)
  refine z.trans ?_
  calc
    _ ≤ s^2*‖h‖^2*(‖w‖*q)^2 := by gcongr
    _ = _ := by ring

include a in
theorem decay (g : G) (hq : 0 ≤ q) (b : Bound (C g) q) (hs : 0 ≤ s)
    (d : gain r ≤ s^2) (k : ℕ) : Bound (C (T^[k] g)) (s^k*q) := by
  induction k with
  | zero => simpa using b
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact a.step _ (by positivity) ih hs d

end Scheme

lemma at_684 {r : ℝ} (p : 0.684 ≤ r) : gain r ≤ 0.68333^2 := by
  unfold gain
  nlinarith only [p,sq_nonneg (r-0.684)]

lemma at_716 {r : ℝ} (p : 0.71634 ≤ r) : gain r ≤ 0.65108^2 := by
  unfold gain
  nlinarith only [p,sq_nonneg (r-0.71634)]


end
end Linnik2.Ladder

end

/- LadderFilter -/
section
namespace Linnik2.Ladder
open Finset
noncomputable section

open scoped InnerProductSpace
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {T : Module.End ℂ G}

structure Contract (T : Module.End ℂ G) : Prop where
  sa : T.IsSymmetric
  norm : ∀ x, ‖T x‖ ≤ ‖x‖

namespace Contract
variable (d : Contract T)

include d in
lemma power (k : ℕ) : Contract (T^k) := by
  refine ⟨d.sa.pow k, ?_⟩
  intro x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact (d.norm _).trans ih

def drop (T : Module.End ℂ G) := 1-T*T

include d in
lemma loss (x : G) : ‖drop T x‖^2 + ‖T x‖^2 ≤ ‖x‖^2 := by
  rw [drop,LinearMap.sub_apply,one_apply_eq_self,mul_apply_eq_comp,
    norm_sub_sq (𝕜:=ℂ),←d.sa,inner_self_eq_norm_sq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (d.norm (T x)) 2]

include d in
lemma filtering : Contract (drop T) := by
  constructor
  · rw [drop,←sq]
    exact LinearMap.IsSymmetric.one.sub (d.sa.pow _)
  intro x
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [d.loss x,sq_nonneg ‖T x‖]

lemma swap (x : G) : T (drop T x) = drop T (T x) := by
  simp only [drop,LinearMap.sub_apply,one_apply_eq_self,mul_apply_eq_comp,map_sub]

include d in
lemma dispel (x : G) (n : ℕ) :
    (n:ℝ)*‖T ((drop T ^ n) x)‖^2 + ‖(drop T ^ n) x‖^2 ≤ ‖x‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (drop T),mul_apply_eq_comp]
    push_cast
    let y := (drop T ^ n) x
    have hb : ‖T (drop T y)‖^2 ≤ ‖T y‖^2 := by
      rw [swap]
      exact pow_le_pow_left₀ (norm_nonneg _) (d.filtering.norm _) _
    change ((n:ℝ)+1)*‖T (drop T y)‖^2 + ‖drop T y‖^2 ≤ _
    change (n:ℝ)*‖T y‖^2 + ‖y‖^2 ≤ _ at ih
    linarith only [ih,d.loss y,hb,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) n)]

include d in
lemma growth {x : G} {a : ℝ} (ha : 0 < a) (b : a*‖x‖ < ‖T x‖) (k : ℕ) :
    a^k*‖x‖ ≤ ‖(T^k) x‖ := by
  have step (y : G) (hy : a*‖y‖ < ‖T y‖) : a*‖T y‖ < ‖T (T y)‖ := by
    have hy' : 0 < ‖y‖ := by
      exact lt_of_le_of_lt (mul_nonneg ha.le (norm_nonneg _)) (hy.trans_le (d.norm _))
    have h : ‖T y‖^2 ≤ ‖y‖*‖T (T y)‖ := by
      rw [←inner_self_eq_norm_sq (𝕜:=ℂ),d.sa]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hu : 0 < ‖T y‖ := lt_trans (by positivity) hy
    apply lt_of_mul_lt_mul_left _ hy'.le
    linarith only [h,mul_lt_mul_of_pos_right hy hu]
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ T,mul_apply_eq_comp,pow_succ a,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left b.le (by positivity)) (ih (step x b))

end Contract

end
end Linnik2.Ladder

end

/- LadderMoments -/
section
namespace Linnik2.Ladder
open Finset
noncomputable section

open scoped InnerProductSpace
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {T : Module.End ℂ G}

namespace Contract
variable (d : Contract T) {v g : G} {C s : ℝ}

include d in
lemma drop_step (y z : G) :
    ⟪v - drop T y,z⟫_ℂ =
      ⟪v-y,z⟫_ℂ + (⟪v,T (T z)⟫_ℂ - ⟪v-y,T (T z)⟫_ℂ) := by
  simp only [drop,LinearMap.sub_apply,one_apply_eq_self,mul_apply_eq_comp,inner_sub_left]
  rw [d.sa,d.sa]
  ring

include d in
lemma shift {m : ℕ} (y : G) (k : ℕ) :
    ⟪v - drop (T^m) y,(T^k) g⟫_ℂ =
      ⟪v-y,(T^k) g⟫_ℂ +
      (⟪v,(T^(m+m+k)) g⟫_ℂ - ⟪v-y,(T^(m+m+k)) g⟫_ℂ) := by
  rw [(d.power m).drop_step,pow_add T (m+m),pow_add T m]
  simp only [mul_apply_eq_comp]

include d in
lemma damp {n m : ℕ} (hs : 0 ≤ s) (hc : 0 ≤ C)
    (moment : ∀ k : ℕ, ‖⟪v,(T^k) g⟫_ℂ‖ ≤ s^k*C)
    (b : 2*n*s^(m+m) ≤ 1) (k : ℕ) :
    ‖⟪v - (drop (T^m)^n) v,(T^k) g⟫_ℂ‖ ≤ 2*n*s^(m+m)*(s^k*C) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have b' : 2*n*s^(m+m) ≤ 1 := le_trans (by gcongr; omega) b
    have q := ih b' (m+m+k)
    have w := q.trans (mul_le_of_le_one_left (by positivity) b')
    rw [pow_succ' (drop (T^m)),mul_apply_eq_comp,d.shift]
    apply le_trans (norm_add_le _ _)
    refine le_trans (add_le_add (ih b' k) ((norm_sub_le _ _).trans
      (add_le_add (moment (m+m+k)) w))) ?_
    rw [pow_add s (m+m)]
    push_cast
    exact le_of_eq (by ring)

include d in
lemma damp_zero {n m : ℕ} (hs : 0 ≤ s) (hc : 0 ≤ C)
    (moment : ∀ k : ℕ, ‖⟪v,(T^k) g⟫_ℂ‖ ≤ s^k*C) (b : 2*n*s^(m+m) ≤ 1) :
    ‖⟪v - (drop (T^m)^n) v,g⟫_ℂ‖ ≤ 2*n*s^(m+m)*C := by
  simpa only [pow_zero,one_apply_eq_self,one_mul] using d.damp hs hc moment b 0

end Contract

end
end Linnik2.Ladder

end

/- LadderBalance -/
section
namespace Linnik2.Ladder
open Finset
noncomputable section

/-- Pick the degrees of a polynomial which suppresses the high spectrum
but hardly affects the low moments. -/
lemma schedule {s t ε : ℝ} (hs : 0 ≤ s) (st : s < t) (ht : t ≤ 1) (he : 0 < ε) :
    ∃ m n : ℕ, 9 ≤ (n:ℝ)*t^(m+m) ∧ 2*n*s^(m+m) < ε := by
  have h : 0 < t := hs.trans_lt st
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 20 by positivity)
    (show s^2/t^2 < 1 by
      exact (div_lt_one (by positivity)).mpr ((sq_lt_sq₀ hs h.le).mpr st))
  rw [div_pow,←pow_mul,←pow_mul,two_mul,div_lt_div_iff₀ (by positivity) (by norm_num)] at hm
  let n : ℕ := ⌈9 / t^(m+m)⌉₊
  have lo : 9 ≤ (n:ℝ)*t^(m+m) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hi : (n:ℝ)*t^(m+m) ≤ 10 := calc
    _ ≤ (9 / t^(m+m)+1)*t^(m+m) :=
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by positivity)
    _ ≤ 10 := by
      rw [add_mul,div_mul_cancel₀ _ (by positivity)]
      linarith only [pow_le_one₀ (n:=m+m) h.le ht]
  refine ⟨m,n,lo,?_⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ t^(m+m) by positivity)
  linarith only [hm,mul_le_mul_of_nonneg_right hi (show 0 ≤ s^(m+m) by positivity)]

open scoped InnerProductSpace
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {T : Module.End ℂ G}

lemma proximity {v y g : G} (p : ‖y‖ ≤ ‖v‖) :
    ‖v-y‖^2 ≤ 2*‖⟪v-y,g⟫_ℂ‖ + 4*‖v‖*‖v-g‖ := by
  have e : ‖⟪v-y,v⟫_ℂ‖ ≤ ‖⟪v-y,g⟫_ℂ‖ + (2*‖v‖)*‖v-g‖ := by
    have eq : ⟪v-y,v⟫_ℂ = ⟪v-y,g⟫_ℂ + ⟪v-y,v-g⟫_ℂ := by
      rw [inner_sub_right]; ring
    rw [eq]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_inner_le_norm _ _).trans ?_))
    exact mul_le_mul_of_nonneg_right (by linarith only [norm_sub_le v y,p]) (norm_nonneg _)
  have a := (RCLike.re_le_norm ⟪v-y,v⟫_ℂ).trans e
  rw [inner_sub_left,map_sub,inner_self_eq_norm_sq] at a
  rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ)]
  linarith only [a,pow_le_pow_left₀ (norm_nonneg _) p 2]


end
end Linnik2.Ladder

end

/- SpireSeed -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

namespace ScreenOp
variable {p p₀ p₁ : ScreenOp} {x y z₀ t₀ : ℝ}

def mon : ℕ → ScreenOp
  | 0 => unchanged
  | m+1 => seq (mon m) move

def fill (m : ℕ) : ℕ → ScreenOp
  | 0 => mon m
  | n+1 => diff (fill m n) (seq (mon m) (diff (fill m n) unchanged))

lemma mon_poly (m : ℕ) (x : ℝ) : (mon m).poly x = x^m := by
  induction m with
  | zero => simp only [mon,poly,pow_zero]
  | succ m ih => rw [mon,poly,ih,poly,pow_succ]

lemma mon_exp (m : ℕ) (x : ℝ) : (mon m).expense x = x^m := by
  induction m with
  | zero => simp only [mon,expense,pow_zero]
  | succ m ih => rw [mon,expense,ih,expense,pow_succ]

lemma fill_poly (m n : ℕ) (x : ℝ) :
    (fill m n).poly x = 1-(1-x^m)^(n+1) := by
  induction n with
  | zero => rw [fill,mon_poly,pow_one]; ring
  | succ n ih =>
    simp only [fill,poly,mon_poly,ih]
    rw [pow_succ _ (n+1)]
    ring

lemma fill_exp (hx : 0 ≤ x) (hn : 2*(n+1:ℝ)*x^m ≤ 1) :
    (fill m n).expense x ≤ 2*(n+1:ℝ)*x^m := by
  induction n with
  | zero =>
    rw [fill,mon_exp]
    push_cast
    linarith only [show 0 ≤ x^m by positivity]
  | succ n ih =>
    have hp := pow_nonneg hx m
    push_cast at hn ⊢
    have h₁ : 2*(n+1:ℝ)*x^m ≤ 1 := by linarith only [hp,hn]
    have h₂ := ih h₁
    simp only [fill,expense,mon_exp]
    linarith only [h₂,mul_le_mul_of_nonneg_left (h₂.trans h₁) hp]


end ScreenOp

end
end Linnik2.Mesa

end

/- SpireCover -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

namespace ScreenOp
variable {p p₀ p₁ : ScreenOp} {x y z₀ t₀ : ℝ}

structure Fits (p : ScreenOp) (r s ε : ℝ) : Prop where
  safe : ∀ x ∈ Set.Icc (0:ℝ) 1, p.poly x ∈ Set.Icc (0:ℝ) 1
  low : ∀ x ∈ Set.Icc (0:ℝ) 1, x ≤ r → p.poly x ≤ ε
  high : ∀ x ∈ Set.Icc (0:ℝ) 1, s ≤ x → 1-p.poly x ≤ ε
  fee : p.expense 0.468 ≤ ε

lemma calm (hx : x ∈ Set.Icc (0:ℝ) 1) (hn : 9 ≤ (n:ℝ)*x) : (1-x)^n ≤ 0.1 := by
  have hp := sub_nonneg.mpr hx.2
  have he : 10 ≤ (1+x)^n := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith only [hx.1] : -2 ≤ x) n)
    linarith only [hn]
  have hl := mul_le_mul_of_nonneg_right he (pow_nonneg hp n)
  rw [←mul_pow] at hl
  have ht := pow_le_one₀ (mul_nonneg (by linarith only [hx.1] : 0 ≤ 1+x) hp)
    (by nlinarith only [sq_nonneg x]) (n:=n)
  linarith only [hl,ht]

lemma fits_fill (hr : 0.468 ≤ r) (hl : 2*(n+1:ℝ)*r^m ≤ 0.1)
    (hs : 0 ≤ s) (hu : 9 ≤ (n+1:ℝ)*s^m) :
    Fits (fill m n) r s 0.1 := by
  constructor
  · intro x hx
    rw [fill_poly]
    have h₀ := sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2 (n:=m))
    exact ⟨sub_nonneg.mpr (pow_le_one₀ h₀ (sub_le_self _ (pow_nonneg hx.1 _))),
      sub_le_self _ (pow_nonneg h₀ _)⟩
  · intro x hx hxr
    rw [fill_poly]
    have he := one_add_mul_le_pow (by linarith only [pow_le_one₀ hx.1 hx.2 (n:=m)] :
      (-2:ℝ) ≤ -(x^m)) (n+1)
    push_cast at he
    rw [←sub_eq_add_neg] at he
    linarith only [he,hl,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxr m)
      (show 0 ≤ (n:ℝ)+1 by positivity)]
  · intro x hx hxs
    rw [fill_poly,sub_sub_cancel]
    refine calm ⟨pow_nonneg hx.1 _,pow_le_one₀ hx.1 hx.2⟩ ?_
    push_cast
    exact hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hxs _) (by positivity))
  have ht := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr m)
    (by positivity : (0:ℝ) ≤ 2*(n+1:ℝ))).trans hl
  exact (fill_exp (by norm_num) (ht.trans (by norm_num))).trans ht


end ScreenOp

end
end Linnik2.Mesa

end

/- SpireBoost -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

namespace ScreenOp
variable {p p₀ p₁ : ScreenOp} {x y z₀ t₀ : ℝ}

theorem seed (hr : 0.468 ≤ r) (he : r < s) (hs : s ≤ 1) :
    ∃ p, Fits p r s 0.1 := by
  have hx : 0 ≤ r := by linarith only [hr]
  obtain ⟨m,n,hm,hn⟩ := Ladder.schedule hx he hs (by norm_num : (0:ℝ) < 0.1)
  cases n with
  | zero => norm_num at hm
  | succ n =>
    push_cast at hm hn
    exact ⟨_,fits_fill hr hn.le (hx.trans he.le) hm⟩

def boost (p : ScreenOp) :=
  seq (seq p p) (diff unchanged (diff (diff p unchanged) (diff unchanged p)))

def enhance (x : ℝ) := x^2*(3-2*x)

lemma boost_poly (p : ScreenOp) (x : ℝ) : p.boost.poly x = enhance (p.poly x) := by
  simp only [boost,poly,enhance]
  ring

lemma boost_exp (p : ScreenOp) (x : ℝ) :
    p.boost.expense x = (p.expense x)^2*(3+2*p.expense x) := by
  simp only [boost,expense]
  ring

lemma enhance_flip (x : ℝ) : 1-enhance x = enhance (1-x) := by
  unfold enhance
  ring

lemma enhance_ok (hx : x ∈ Set.Icc (0:ℝ) 1) : enhance x ∈ Set.Icc (0:ℝ) 1 := by
  have h (t : ℝ) (ht : t ≤ 1) : 0 ≤ enhance t :=
    mul_nonneg (sq_nonneg _) (by linarith only [ht])
  exact ⟨h x hx.2,sub_nonneg.mp ((enhance_flip x).symm ▸ h _ (sub_le_self 1 hx.1))⟩

lemma enhance_small (hx : 0 ≤ x) (he : x ≤ ε) : enhance x ≤ 5*ε^2 :=
  by unfold enhance; nlinarith only [pow_le_pow_left₀ hx he 2,sq_nonneg x,
    mul_nonneg (sq_nonneg x) hx]


end ScreenOp

end
end Linnik2.Mesa

end

/- SpirePolish -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

namespace ScreenOp
variable {p p₀ p₁ : ScreenOp} {x y z₀ t₀ : ℝ}

def errorAt (k : ℕ) := (2:ℝ)⁻¹^((2:ℕ)^k)/5

lemma error_nn (k : ℕ) : 0 ≤ errorAt k := by unfold errorAt; positivity
lemma error_le (k : ℕ) : errorAt k ≤ 1 := by
  have h := pow_le_one₀ (n:=(2:ℕ)^k) (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  unfold errorAt
  linarith only [h]

lemma error_next (k : ℕ) : errorAt (k+1) = 5*errorAt k^2 := by
  unfold errorAt
  rw [pow_succ (2:ℕ),pow_mul]
  ring

lemma Fits.boost (hp : Fits p r s ε) (he : ε ≤ 1) :
    Fits p.boost r s (5*ε^2) := by
  refine ⟨fun x hx => ?_,fun x hx hy => ?_,fun x hx hy => ?_,?_⟩
  · rw [boost_poly]
    exact enhance_ok (hp.safe _ hx)
  · rw [boost_poly]
    exact enhance_small (hp.safe _ hx).1 (hp.low x hx hy)
  · rw [boost_poly,enhance_flip]
    exact enhance_small (sub_nonneg.mpr (hp.safe _ hx).2) (hp.high _ hx hy)
  rw [boost_exp,mul_comm]
  exact mul_le_mul (by linarith only [hp.fee,he])
    (pow_le_pow_left₀ (p.expense_pos (by norm_num)).le hp.fee 2) (sq_nonneg _) (by norm_num)

def polish (p : ScreenOp) (k : ℕ) := boost^[k] p

lemma Fits.polished (hp : Fits p r s 0.1) (k : ℕ) : Fits (p.polish k) r s (errorAt k) := by
  induction k with
  | zero =>
    rw [show errorAt 0 = 0.1 by norm_num [errorAt] ]
    exact hp
  | succ k ih =>
    rw [polish,Function.iterate_succ_apply',error_next]
    exact ih.boost (error_le k)


end ScreenOp

end
end Linnik2.Mesa

end

/- SpireCeiling -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

namespace ScreenOp
variable {p p₀ p₁ : ScreenOp} {x y z₀ t₀ : ℝ}

lemma expense_ge (p : ScreenOp) : 1 ≤ p.expense 1 := by
  induction p with
  | unchanged | move => exact le_rfl
  | diff p q hp hq => exact hp.trans (le_add_of_nonneg_right (zero_le_one.trans hq))
  | seq p q hp hq => exact one_le_mul_of_one_le_of_one_le hp hq

lemma expense_boost (p : ScreenOp) :
    5*p.boost.expense 1 ≤ (5*p.expense 1)^3 := by
  rw [boost_exp]
  have hp := p.expense_ge
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (p.expense 1)),sq_nonneg (p.expense 1)]

lemma polish_bound (hp : 5*p.expense 1 ≤ 2^m) (k : ℕ) :
    5*(p.polish k).expense 1 ≤ 2^(m*3^k) := by
  induction k with
  | zero => simpa only [pow_zero,mul_one,polish,Function.iterate_zero_apply]
  | succ k ih =>
    rw [polish,Function.iterate_succ_apply',pow_succ (3:ℕ),←mul_assoc,pow_mul (2:ℝ) _ 3]
    refine (expense_boost _).trans (pow_le_pow_left₀ ?_ ih 3)
    exact mul_nonneg (by norm_num) ((p.polish k).expense_pos zero_lt_one).le

lemma total_bound (p : ScreenOp) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, 5*(p.polish k).expense 1 ≤ 2^(m*3^k) := by
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
      (5*p.expense 1))).exists
  exact ⟨m,hm,polish_bound he⟩


end ScreenOp

end
end Linnik2.Mesa

end

/- SpirePair -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

namespace ScreenOp
variable {p p₀ p₁ : ScreenOp} {x y z₀ t₀ : ℝ}

def lowFee (k : ℕ) := (2:ℝ)⁻¹^((2:ℕ)^k)
lemma lowFee_pos (k : ℕ) : 0 < lowFee k := by unfold lowFee; positivity

lemma rate_under (k : ℕ) : errorAt k ≤ lowFee k :=
  div_le_self (lowFee_pos k).le (by norm_num : (1:ℝ) ≤ 5)

def inset (p q : ScreenOp) (k : ℕ) := seq (q.polish (2*k)) (p.polish k)
def rest (p q : ScreenOp) (k : ℕ) := diff (p.polish k) (inset p q k)

lemma inset_poly (p q : ScreenOp) (k : ℕ) (x : ℝ) :
    (p.inset q k).poly x = (q.polish (2*k)).poly x * (p.polish k).poly x := rfl

lemma rest_poly (p q : ScreenOp) (k : ℕ) (x : ℝ) :
    (p.rest q k).poly x = (1-(q.polish (2*k)).poly x) * (p.polish k).poly x := by
  rw [rest,poly,inset_poly,sub_mul,one_mul]

structure Pair (p q : ScreenOp) (r s : ℝ) : Prop where
  first : Fits p r s 0.1
  second : Fits q 0.468 r 0.1

lemma Pair.safe (hp : Pair p₀ p₁ r s) (k : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (p₀.inset p₁ k).poly x ∈ Set.Icc (0:ℝ) 1 := by
  have hm := (hp.first.polished k).safe _ hx
  have hn := (hp.second.polished (2*k)).safe _ hx
  rw [inset_poly]
  exact ⟨mul_nonneg hn.1 hm.1,(mul_le_of_le_one_right hn.1 hm.2).trans hn.2⟩

lemma Pair.small (hp : Pair p₀ p₁ r s) (k : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hl : x ≤ 0.468) : |(p₀.inset p₁ k).poly x| ≤ lowFee (2*k) := by
  rw [abs_of_nonneg (hp.safe k hx).1,inset_poly]
  exact (mul_le_of_le_one_right ((hp.second.polished _).safe _ hx).1
    ((hp.first.polished _).safe _ hx).2).trans
      (((hp.second.polished _).low _ hx hl).trans (rate_under _))


end ScreenOp

end
end Linnik2.Mesa

end

/- SpireRest -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

namespace ScreenOp
variable {p p₀ p₁ : ScreenOp} {x y z₀ t₀ : ℝ}

lemma lowFee_anti : Antitone lowFee := by
  intro a b hab
  exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
    (Nat.pow_le_pow_right (by decide) hab)

lemma Pair.remainder (hp : Pair p₀ p₁ r s) (k : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |(p₀.rest p₁ k).poly x| ≤ lowFee k := by
  have hf := hp.first.polished k
  have hg := hp.second.polished (2*k)
  have ha := hf.safe x hx
  have hb := hg.safe x hx
  rw [rest_poly,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hb.2) ha.1)]
  rcases le_total x r with hl | hl
  · exact (mul_le_of_le_one_left ha.1 (sub_le_self _ hb.1)).trans
      ((hf.low _ hx hl).trans (rate_under _))
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hb.2) ha.2).trans
    ((hg.high _ hx hl).trans ((rate_under _).trans (lowFee_anti (by omega))))

lemma paired (hr : 0.468 < r) (hs : r < s) (he : s ≤ 1) :
    ∃ p q, Pair p q r s := by
  obtain ⟨p,hp⟩ := seed hr.le hs he
  obtain ⟨q,hq⟩ := seed le_rfl hr (hs.le.trans he)
  exact ⟨p,q,hp,hq⟩

lemma price_split (p q : ScreenOp) (k : ℕ) :
    (p.rest q k).expense 1 = (p.polish k).expense 1 +
      (q.polish (2*k)).expense 1*(p.polish k).expense 1 := rfl

lemma price_max (p q : ScreenOp) (k : ℕ) :
    (p.polish k).expense 1 ≤ (p.rest q k).expense 1 ∧
    (p.inset q k).expense 1 ≤ (p.rest q k).expense 1 := by
  rw [rest,expense]
  exact ⟨le_add_of_nonneg_right ((p.inset q k).expense_pos zero_lt_one).le,
    le_add_of_nonneg_left ((p.polish k).expense_pos zero_lt_one).le⟩


end ScreenOp

end
end Linnik2.Mesa

end
