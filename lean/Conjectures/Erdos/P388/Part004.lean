import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Rational.Probe
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.AxisPowers
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Bounds
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Defs
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Eval
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.WeightsBasic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.WeightsSubst
import Conjectures.Erdos.P388.Part001
import Conjectures.Erdos.P388.Part002
import Conjectures.Erdos.P388.Part003
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- OAI.NumberTheory.ABC.Rational.Selection
section FileSelection
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open Filter OAI.NumberTheory.ABC.Witt Vanishing

theorem const_sublist {α : Type*} [Fintype α] [Nonempty α] {m n : ℕ}
    (f : Fin m → α) (h : Fintype.card α * n ≤ m) :
    ∃ e : Fin n ↪o Fin m, ∃ a, ∀ i, f (e i) = a := by
  classical
  obtain ⟨a, ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (show Fintype.card α * n ≤ Fintype.card (Fin m) by rwa [Fintype.card_fin])
  exact ⟨Finset.orderEmbOfCardLe _ ha, a,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ ha i)).2⟩

private theorem exclude {α : Type*} {m n : ℕ}
    {f : Fin m → α} (hf : Function.Injective f)
    (s : Finset α) (h : n + s.card ≤ m) :
    ∃ e : Fin n ↪o Fin m, ∀ i, f (e i) ∉ s := by
  classical
  let bad (i) := f i ∈ s
  have hl : (Finset.univ.filter bad).card ≤ s.card :=
    Finset.card_le_card_of_injOn f (fun _ hi => (Finset.mem_filter.mp hi).2) hf.injOn
  have hu : n ≤ (Finset.univ.filter (fun i => ¬ bad i)).card := by
    have ht := Finset.card_filter_add_card_filter_not (s := Finset.univ) bad
    rw [Finset.card_univ, Fintype.card_fin] at ht
    omega
  exact ⟨Finset.orderEmbOfCardLe _ hu,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ hu i)).2⟩

private theorem height_eq {x y : Triple} (h : x.a * y.b = y.a * x.b) : x.H = y.H := by
  have ha : x.a = y.a := by
    apply Nat.dvd_antisymm
    · apply x.cop.dvd_of_dvd_mul_right
      rw [← h]
      exact dvd_mul_right ..
    · apply y.cop.dvd_of_dvd_mul_right
      rw [h]
      exact dvd_mul_right ..
  rw [ha] at h
  have hb := Nat.eq_of_mul_eq_mul_left y.apos h
  unfold Triple.H
  rw [← x.add, ← y.add, ha, hb]

private theorem ratios_distinct {ι : Type*} [Finite ι] {t : ι → Triple}
    (ht : Function.Injective (fun i => (t i).H)) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, ((t i).b : ZMod p) ≠ 0) ∧
      Function.Injective (fun i => ((t i).a : ZMod p) / (t i).b) := by
  have h₁ : ∀ᶠ p : ℕ in atTop, ∀ i, (t i).b < p :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  have h₂ : ∀ᶠ p : ℕ in atTop, ∀ i j, (t i).a * (t j).b < p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [h₁, h₂] with p hp hb
  intro inst
  have hnon : ∀ i, ((t i).b : ZMod p) ≠ 0 := by
    intro i hi
    exact (Nat.not_le_of_gt (hp i)) (Nat.le_of_dvd (t i).bpos ((ZMod.natCast_eq_zero_iff ..).mp hi))
  refine ⟨hnon, ?_⟩
  intro i j hij
  apply ht
  apply height_eq
  apply Nat.ModEq.eq_of_lt_of_lt _ (hb i j) (hb j i)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul]
  exact (div_eq_div_iff (hnon i) (hnon j)).mp hij

namespace Param

variable (P : Param) [NeZero P.s]

def Ready {p : ℕ} [Fact p.Prime]
    (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)))
    (t : Triple) : Prop :=
  ∀ T : ℕ, P.s ^ 6 ∣ T →
    ∃ f, TargetGood P.eps (T * (p : ℝ) ^ (P.s - 1)) c f ∧
      waeval ![(t.a : W p P.s (ZMod p)), (t.b : W p P.s (ZMod p))] f ≠ 0

theorem selectTargets
    (htarget : TargetLemma)
    {n : ℕ} {t : Fin (n + P.exclusions) → Triple} (ht : P.Spaced t)
    (c : ∀ p [Fact (Nat.Prime p)], Fin 3 → Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)))
    (hinv : ∀ p [Fact (Nat.Prime p)] i, ∃ d : Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)),
      c p i * d = 1) :
    ∃ e : Fin n ↪o Fin (n + P.exclusions),
      ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ i, P.Ready (c p) (t (e i)) := by
  have hε : 2 * (P.s : ℝ) ≤ P.eps * ((P.s ^ 6 : ℕ) : ℝ) := calc
    _ ≤ (P.eps * P.s) * P.s :=
      mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
        P.s_pos.le
    _ ≤ _ := by
      rw [mul_assoc, ← pow_two, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le_s (by decide)) P.epos.le
  have hs : 2 ≤ P.s := by
    exact_mod_cast (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 10) P.s_lower)
  have haux := htarget (ι := Fin 3)
    (by apply le_trans _ P.sbig; norm_num) hs le_rfl P.epos (P.ele.trans (by norm_num)) hε
  have hprime : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes

  apply frequently_exists.mp
  refine (hprime.and_eventually (haux.and (ratios_distinct ht.strictMono.injective))).mono ?_
  rintro p ⟨hp, hgood, hratios⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs, h⟩ := hgood (c p) (hinv p)
  obtain ⟨e, he⟩ := exclude hratios.2 s (Nat.add_le_add_left hs n)
  refine ⟨e, inferInstance, fun i => h _ _ ?_ ?_⟩
  · rw [← W.base_apply, map_natCast]; exact hratios.1 _
  · rw [← W.base_apply, ← W.base_apply, map_natCast, map_natCast]; exact he i

end Param

end OAI.NumberTheory.ABC.Rational
end
end
end FileSelection

-- OAI.NumberTheory.ABC.Rational.ResidualLemma
section FileResidualLemma
section
namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt Vanishing

def ResidualLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {ε ρ : ℝ}, (s : ℝ) * ρ ≤ ε / 2 →
    ∀ {σ ι : Type} {E T : ℕ} (F : Form σ E), E < p →
    ∀ {z : ι → σ → ℤ} {iStar : ι},
      (∀ i, eval (z i) (F.a 0) + eval (z i) (F.a 1) = eval (z i) (F.a 2)) →
    ∀ {f : WP (Fin 2) s (ZMod p)},
      TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f →
      waeval (p := p) (A := ZMod p)
        ![eval (z iStar) (F.a 0), eval (z iStar) (F.a 1)] f ≠ 0 →
      HasResidual p s F ε ρ T z iStar

end OAI.NumberTheory.ABC.Rational
end
end FileResidualLemma

-- OAI.NumberTheory.ABC.Rational.Assembly
section FileAssembly
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open Vanishing OAI.NumberTheory.ABC.Witt Filter OAI.NumberTheory.Transcendence.PolyAction

namespace Param

variable {P : Param}

private theorem certificate (hr : ResidualLemma) (hs : SplitLemma)
    [NeZero P.s] {p : ℕ} [Fact p.Prime] (hp : P.E < p)
    {ι : Type} {t : ι → Triple} {z : ι → P.Axis → ℤ} {F : Form P.Axis P.E}
    (he : ∀ i, P.Encodes F (z i) (t i))
    {i₀ : ι} (hready : P.Ready (p := p) fromDir (t i₀))
    {T : ℕ} (hT : Fintype.card P.Axis ≤ T) (hm : P.s ^ 6 ∣ T) :
    HasCert
      (fun i j => (z i j : W p P.s (ZMod p)))
      (fun i ℓ => (F.S P.eps T (P.J T) (z i) ℓ).map Int.cast)
      0 i₀
      (P.scale.Cstar * (T * (p : ℝ) ^ (P.s - 1)))
      (P.rho * (T * (p : ℝ) ^ (P.s - 1))) := by
  obtain ⟨f, hf, hhit⟩ := hready T hm
  have hres : HasResidual p P.s F P.eps P.rho T z i₀ := by
    refine hr ?_ F hp ?_ hf ?_
    · exact P.rho_small.trans (by linarith [P.epos])
    · intro i
      simp only [(he i).eval_entry, ← Nat.cast_add]
      exact congrArg Nat.cast (t i).add
    · simp only [(he i₀).eval_entry, Int.cast_natCast]
      exact hhit
  refine hs hres ?_ P.rho_pos.le (P.rho_le.trans ?_) hT
  · exact_mod_cast ((by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  · linarith [P.ele]

private def asSeed (hP : P.InScale) (ha : Fintype.card P.Axis ≤ P.k ^ 2)
    {F : Form P.Axis P.E}
    {t : Fin P.scale.N → Triple} (hb : ∀ i, P.Bad (t i)) (hspace : P.Spaced t)
    {z : Fin P.scale.N → P.Axis → ℤ} (he : ∀ i, P.Encodes F (z i) (t i)) :
    Seed P.scale where
  s := P.s
  s_lo := by exact_mod_cast ((by norm_num : (10 ^ 6 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  s_hi := le_rfl
  Axis := P.Axis
  Q := P.k ^ 3
  two_le_Q := by
    have hk : (2 : ℝ) ≤ P.k :=
      (by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans (P.s_lower.trans P.k_lower)
    have hk' : 2 ≤ P.k := by exact_mod_cast hk
    exact (by decide : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hk' _)
  power_two := by
    obtain ⟨l, hk⟩ := hP.2
    exact ⟨l * 3, by rw [hk, pow_mul]⟩
  card_le_Q := ha.trans (pow_le_pow_right₀ (by exact_mod_cast P.one_le_k) (by decide))
  n_mult := dvd_of_eq (pow_mul P.k 3 2).symm
  k := P.k
  k_lo := hP.1
  z := z
  H i := (t i).H
  H_ge_sq i := (pow_le_pow_right₀ P.one_le_k (by decide : 2 ≤ 3)).trans (hb i).1
  H_ge_log i := calc
    _ ≤ (P.k : ℝ) * P.k ^ 2 := mul_le_mul_of_nonneg_left
      ((Real.log_le_self (by positivity)).trans (by exact_mod_cast ha)) (by positivity)
    _ = _ ^ 3 := (pow_succ' (P.k : ℝ) 2).symm
    _ ≤ _ := (hb i).1
  H_sep := hspace
  small i := (he i).small

private theorem selected_impossible
    (ho : IntegerObstruction) (hr : ResidualLemma) (hs : SplitLemma)
    [NeZero P.s] (hP : P.InScale) (ha : Fintype.card P.Axis ≤ P.k ^ 2)
    {t : Fin P.scale.N → Triple} (hb : ∀ i, P.Bad (t i)) (hspace : P.Spaced t)
    {z : Fin P.scale.N → P.Axis → ℤ}
    {F : Form P.Axis P.E}
    (hfit : ∀ T : ℕ, P.k ^ 2 ≤ T → P.Fits F T) (he : ∀ i, P.Encodes F (z i) (t i))
    (hfreq : ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      ∀ i, P.Ready (p := p) fromDir (t i)) :
    False := by
  have hmult : ∃ᶠ T : ℕ in atTop, P.s ^ 6 ∣ T :=
    frequently_atTop.mpr fun n =>
      ⟨P.s ^ 6 * n, Nat.le_mul_of_pos_left n (pow_pos (NeZero.pos _) _), dvd_mul_right ..⟩

  apply ho P.scale (asSeed hP ha hb hspace he)
  refine ⟨P.k ^ 5, (hmult.and_eventually (eventually_ge_atTop (P.k ^ 2))).mono ?_⟩
  rintro T ⟨hm, hT⟩
  have hfit' := hfit T hT
  refine ⟨F.Row P.eps T (P.J T), Mon P.Axis (P.J T),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun i => F.S P.eps T (P.J T) (z i), hfit'.row, hfit'.col, ?_,
    fun i => (he i).good T hT, ?_⟩
  · have : (P.k : ℝ) ^ 5 ≤ P.scale.n := by
      change (P.k : ℝ) ^ 5 ≤ ((P.k ^ 6 : ℕ) : ℝ)
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ P.one_le_k (by decide)
    exact hfit'.aspect.trans (add_le_add_left this _)
  · refine (hfreq.and_eventually (eventually_gt_atTop P.E)).mono ?_
    rintro p ⟨⟨hp, hready⟩, hpE⟩
    exact ⟨hp, fun i => certificate hr hs hpE he (hready i) (ha.trans hT) hm⟩

end Param

theorem assemble (ho : IntegerObstruction) (htarget : TargetLemma)
    (hp : ProbeLemma) (hr : ResidualLemma) (hs : SplitLemma) :
    Forbidden := by
  intro P hP t hb hspace
  let : NeZero P.s := ⟨by exact_mod_cast P.s_pos.ne'⟩

  obtain ⟨ha, F, hfit, he⟩ := hp P
  choose code z henc using fun i => he (t i) (hb i)

  have hlen : Fintype.card P.Code * (P.scale.N + P.exclusions) ≤ P.length := by
    unfold Param.Code Param.length
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm P.E 3, le_refl]
  obtain ⟨e, c, hcode⟩ := const_sublist code hlen
  obtain ⟨g, hfreq⟩ := P.selectTargets htarget
    (t := fun i => t (e i))
    (fun _ _ hij => hspace _ _ (e.strictMono hij))
    (fun _ _ => fromDir) (fun _ _ => fromDir_rightInverse)

  refine Param.selected_impossible ho hr hs hP ha
    (fun i => hb (e (g i)))
    (fun _ _ hij => hspace _ _ (e.strictMono (g.strictMono hij)))
    (z := fun i => z (e (g i)))
    (hfit c) (fun i => ?_) hfreq
  rw [← hcode (g i)]
  exact henc _

end OAI.NumberTheory.ABC.Rational
end
end
end FileAssembly

-- OAI.NumberTheory.ABC.Residual.Formal
section FileFormal
section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial

inductive Var (ι : Type*)
  | factor (i : ι)
  | inc
  | other

variable {s : ℕ} {ι R : Type*}

namespace Var

def assign (g : ι → R) (inc other : R) : Var ι → R
  | .factor i => g i
  | .inc => inc
  | .other => other

def base [NeZero s] (i : ι) : Var ι × Fin s := (.factor i, 0)

end Var

def incWt (p : ℕ) : Var ι × Fin s → ℝ :=
  scaledWt p (Var.assign 0 1 0)

variable (p : ℕ) [Fact p.Prime] [Fintype ι] [CommRing R]

def formal (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  waeval (p := p)
    ![(∏ i, wx (.factor i) ^ e i) + wx .inc, wx .other] f

def kept (r : ℝ) (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  keep (fun m => Finsupp.weight (incWt p) m ≤ r) (formal p e f)

def residual [NeZero s] (r : ℝ) (e b : ι → ℕ) (f : WP (Fin 2) s R) :
    WP (Var ι) s R :=
  divAxes (kept p r e f) Var.base b

end OAI.NumberTheory.ABC.Residual
end
end
end FileFormal

-- OAI.NumberTheory.ABC.Residual.Extract
section FileExtract
section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Count Vanishing

variable {p s : ℕ} {R ι : Type} [CommRing R]

variable [NeZero s] [DecidableEq (Var ι)]

private def penalized (p : ℕ) (pen : ℝ) (i : ι) : Var ι × Fin s → ℝ :=
  Pi.single (Var.base i) 1 + pen • incWt p

private theorem penalized_nonneg (p : ℕ) (i : ι) {pen : ℝ} (hpen : 0 ≤ pen)
    (j : Var ι × Fin s) :
    0 ≤ penalized p pen i j := by
  apply add_nonneg
  · rw [Pi.single_apply]
    split <;> simp
  · apply mul_nonneg hpen
    apply mul_nonneg
    · rcases j with ⟨_ | _ | _, _⟩ <;> simp [Var.assign]
    · unfold wt
      positivity

variable [Fact p.Prime] [Fintype ι] [CharP R p]

private theorem low_penalized (stability : StabilityLemma)
    (e : ι → ℕ) {f : WP (Fin 2) s R}
    (i : ι) (he : 0 < e i) (hp : e i < p)
    {d : ℝ} (hf : Low xBase d (powX p (e i) f)) :
    Low (penalized p (e i * s) i) d (formal p e f) := by
  classical
  unfold formal
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply stability (penalized_nonneg p i (by positivity)) he hp hf
  · exact Low.X (by simp [penalized, Var.base, incWt, scaledWt, Var.assign])
  · intro j
    exact Low.X (by simp [penalized, Var.base, incWt, scaledWt, Var.assign, wt])

omit [DecidableEq (Var ι)] in

theorem extract (stability : StabilityLemma)
    {e : ι → ℕ} (he : ∀ i, 0 < e i) (hp : ∀ i, e i < p)
    {f : WP (Fin 2) s R} {ord : ι → ℝ}
    (hf : ∀ i, Low xBase (ord i) (powX p (e i) f))
    {r : ℝ} {b : ι → ℕ}
    (hb : ∀ i, (b i : ℝ) ≤ max 0 (ord i - (e i * (s : ℝ)) * r)) :
    (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f := by
  classical
  apply prod_mul_divAxes
  · intro i j h
    exact Var.factor.inj (congrArg Prod.fst h)
  intro m hm i
  obtain ⟨mh, mh'⟩ := mem_support_keep.mp hm
  have hm' := low_penalized stability e i (he i) (hp i) (hf i) m mh
  rw [penalized, Witt.weight_add, Finsupp.weight_single_index,
    nsmul_eq_mul, mul_one, Witt.weight_smul] at hm'
  rw [← Nat.cast_le (α := ℝ)]
  refine (hb i).trans (max_le (by positivity) (sub_le_iff_le_add.mpr ?_))
  exact hm'.trans (by gcongr)

end OAI.NumberTheory.ABC.Residual
end
end
end FileExtract

-- OAI.NumberTheory.ABC.Residual.Substitute
section FileSubstitute
section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} {ι R : Type*} [CommRing R] [Fact p.Prime]

theorem high_formal_sub_kept [Fintype ι] (r : ℝ)
    (e : ι → ℕ) (f : WP (Fin 2) s R) :
    High (incWt p) r (formal p e f - kept p r e f) :=
  fun m hm => lt_of_not_ge (onSupp_sub_keep _ _ m hm)

theorem waeval_formal [Fintype ι] {A : Type*} [CommRing A] [Algebra R A]
    (e : ι → ℕ) (f : WP (Fin 2) s R) (g : ι → W p s A) (Δ y : W p s A) :
    waeval (Var.assign g Δ y) (formal p e f) =
      waeval ![(∏ i, g i ^ e i) + Δ, y] f := by
  rw [formal, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp [Var.assign], by simp [Var.assign]⟩

variable [Fintype ι] {σ : Type*}

theorem jet_substitute [NeZero s]
    {e b : ι → ℕ} {f : WP (Fin 2) s R} {r : ℝ}
    (hextract : (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f)
    {z : σ → W p s R}
    (g : ι → W p s (WP σ s R)) (Δ y : W p s (WP σ s R))
    (hΔ : WLow (wt p) 1 (W.map (shift z) Δ)) :
    Jet z r (waeval ![(∏ i, g i ^ e i) + Δ, y] f)
      ((∏ i, W.base (g i) ^ b i) *
       waeval (Var.assign g Δ y) (residual p r e b f)) := by
  have eq : (∏ i, W.base (g i) ^ b i) *
      waeval (Var.assign g Δ y) (residual p r e b f) =
      waeval (Var.assign g Δ y) (kept p r e f) := by
    simp [← hextract, Var.base, Var.assign, W.base_apply]
  rw [eq, ← waeval_formal, Jet, ← map_sub, algHom_waeval]
  apply (high_formal_sub_kept r e f).aeval
  have hw (i : σ × Fin s) : 0 ≤ wt p i := by unfold wt; positivity
  rintro ⟨v, j⟩
  cases v
  · simp [incWt, scaledWt, Var.assign]
    exact Low.any hw
  · exact hΔ j
  · simp [incWt, scaledWt, Var.assign]
    exact Low.any hw

end OAI.NumberTheory.ABC.Residual
end
end
end FileSubstitute

-- OAI.NumberTheory.ABC.Residual.CutCost
section FileCutCost
section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {ι R : Type*} [CommRing R] [Fact p.Prime] [NeZero s] [Fintype ι]

theorem deg_residual {e : ι → ℕ} {f : WP (Fin 2) s R}
    {w : Var ι × Fin s → ℝ} {d : ℝ}
    (hf : Deg w d (formal p e f)) (r : ℝ) (b : ι → ℕ) :
    Deg w (d - ∑ i, b i * w (Var.base i)) (residual p r e b f) :=
  (hf.keep _).divAxes _ _

theorem deg_residual_scaled {e : ι → ℕ} {f : WP (Fin 2) s R}
    {g : ι → ℝ} {c c' y d : ℝ}
    (hf : Deg (scaledWt p (Var.assign g c y)) d (formal p e f))
    (hc : c ≤ c') (r : ℝ) (b : ι → ℕ) :
    Deg (scaledWt p (Var.assign g c' y)) (d + (c' - c) * r - ∑ i, b i * g i)
      (residual p r e b f) := by
  have hd : Deg (incWt p) r (kept p r e f) := onSupp_keep _ _
  have h : Deg (scaledWt p (Var.assign g c' y)) (d + (c' - c) * r) (kept p r e f) := by
    rw [show scaledWt p (s := s) (Var.assign g c' y) =
      scaledWt p (Var.assign g c y) + (c' - c) • incWt p by
        funext ⟨v, j⟩
        cases v <;> simp [incWt, scaledWt, Var.assign]
        ring]
    exact (hf.keep _).add_weight (hd.scaled (sub_nonneg.mpr hc))
  simpa [residual, scaledWt, Var.base, Var.assign, wt] using h.divAxes Var.base b

end OAI.NumberTheory.ABC.Residual
end
end
end FileCutCost

-- OAI.NumberTheory.ABC.Residual.Budget
section FileBudget
section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

variable {p s : ℕ} {R ι : Type*} [CommRing R] [Fintype ι]
  {e : ι → ℕ} {f : WP (Fin 2) s R} {D : ℝ}

theorem deg_cheaper {x y d : ℝ}
    (hy : 0 ≤ y) (hx : x ≤ y)
    (hf : Deg (wt p) D f) (hf' : Low (xWt p) d f) :
    Deg (scaledWt p ![x, y]) (y * D - (y - x) * d) f := by
  rw [show scaledWt p (s := s) ![x, y] =
    y • wt p - (y - x) • xWt p by
      funext ⟨i, j⟩
      fin_cases i <;> simp [scaledWt, xWt]
      ring]
  exact (hf.scaled hy).sub_weight (hf'.scaled (sub_nonneg.mpr hx))

variable [Fact p.Prime]

theorem deg_formal {g : ι → ℝ} {x y : ℝ}
    (hf : Deg (scaledWt p ![x, y]) D f)
    (hg : ∑ i, e i * g i ≤ x) :
    Deg (scaledWt p (Var.assign g x y)) D (formal p e f) := by
  apply hf.waeval_scaled
  refine Fin.forall_fin_two.mpr ⟨?_, WDeg.wx_scaled⟩
  refine WDeg.add (WDeg.mono ?_ hg) WDeg.wx_scaled
  exact WDeg.prod fun i _ => WDeg.wx_scaled.pow _

theorem deg_formal_energy [CharP R p]
    (hf : Deg (energy p) D f) :
    Deg (energy p) D (formal p e f) := by
  apply hf.waeval_energy
  refine Fin.forall_fin_two.mpr ⟨?_, WEnergy.wx⟩
  refine WEnergy.add ?_ WEnergy.wx
  exact WEnergy.prod fun i _ => WEnergy.wx.pow _

variable [NeZero s]

theorem deg_residual_cheaper {g : ι → ℝ} {x y d c : ℝ}
    (hy : 0 ≤ y) (hx : x ≤ y) (hc : x ≤ c)
    (hf : Deg (wt p) D f) (hf' : Low (xWt p) d f)
    (hg : ∑ i, e i * g i ≤ x) (r : ℝ) (b : ι → ℕ) :
    Deg (scaledWt p (Var.assign g c y))
      (y * D - (y - x) * d + (c - x) * r - ∑ i, b i * g i)
      (residual p r e b f) :=
  deg_residual_scaled (deg_formal (deg_cheaper hy hx hf hf') hg) hc _ _

theorem deg_residual_energy [CharP R p]
    (hf : Deg (energy p) D f) (r : ℝ) (b : ι → ℕ) :
    Deg (energy p) D (residual p r e b f) := by
  simpa [Var.base, energy] using
    deg_residual (deg_formal_energy (e := e) hf) r b

end OAI.NumberTheory.ABC.Residual
end
end
end FileBudget
