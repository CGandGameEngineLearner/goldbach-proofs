import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U73
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger074 for the common LinnikFiveUnconditional environment.

/- KatsuraToll -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

variable {H L : Program}
variable {C : Clash} {ρ : Law}

theorem Choir.weighted_paid (he : Choir ρ C)
    (hh : Bounded H) (hl : Bounded L) (hs : ∀ {d} (u v : Fin d → ℝ), valid u → valid v →
      0 < H d u → 0 < H d v → C u v)
    (hc : Covers C H L) :
    Pays (weighted ρ H L) 2.2043 := by
  apply approximate
  intro η hη
  obtain ⟨n,hn₀,hn⟩ := size_choice hη
  refine ⟨mix ρ H L n,?_,?_⟩
  · refine pays_mean (P:=fun i : Fin n => slice ρ H L i) (fun i => ?_) (fun _ _ _ _ _ => le_rfl)
    apply he.paid
    rintro d u v hu hv h₁ (h₂|h₂)
    · exact hs _ _ hu hv ((line_mem i).1.trans_le h₁) ((line_mem i).1.trans_le h₂)
    exact hc u v hu hv ((line_sum i).trans_le (add_le_add h₁ h₂))
  intro d X _ _ y
  have hv : valid (envelope d y) := ⟨NeZero.ne _,envelope_mem _ y⟩
  exact weighted_le ρ (selected_mem ρ y) (hh _ hv) (hl _ hv) hn

variable {x y z w p : ℝ}
lemma collision (hp : 0 < p) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hw : w ∈ Set.Icc (0:ℝ) 1) (ha : 0 < primary p z x) (hb : 0 < primary p w y) :
    p*z < x ∧ 0 < y ∧ p*w < x*w+(1-z)*y := by
  have hx := paid_more hp hz ha
  have hy := paid_more hp hw hb
  have hz' : 0 < 1-z := pos_of_mul_pos_right (portion_le
    (mul_nonneg hp.le (sub_nonneg.mpr hz.2)) ha).1 hp.le
  exact ⟨hx,(mul_nonneg hp.le hw.1).trans_lt hy,by
    linarith only [mul_lt_mul_of_pos_left hy hz',mul_le_mul_of_nonneg_right hx.le hw.1]⟩

variable {D : Program}

structure Shareable (ρ : Law) (p : ℝ) (D : Program) (C : Clash) : Prop where
  hp : 0 < p
  pairs : ∀ {d} (u v : Fin d → ℝ), valid u → valid v →
    p*selected ρ d u < D d u → 0 < D d v →
    p*selected ρ d v < D d u * selected ρ d v + (1-selected ρ d u) * D d v → C u v

theorem Choir.cost (he : Choir ρ C) (ht : Shareable ρ p D C) :
    Pays (Canopy.cost ρ p D) 2.2043 := by
  apply he.weighted_paid
  · exact fun _ _ => (climb_mem _).2
  · exact fun _ _ => (climb_mem _).2
  · intro d u v hu hv hx hy
    obtain ⟨h₁,h₂,h₃⟩ := collision ht.hp (hu.select ρ) (hv.select ρ) hx hy
    exact ht.pairs _ _ hu hv h₁ h₂ h₃
  intro d u v hu hv h
  obtain ⟨h₁,h₂,_,h₄⟩ := collide ht.hp (hu.select ρ) (hv.select ρ) h
  exact ht.pairs _ _ hu hv h₁ h₂ h₄

def Choir.tool (he : Choir ρ C) (ht : Shareable ρ p D C) : Tool :=
  ⟨⟨Canopy.cost ρ p D,2.2043,by norm_num,he.cost ht,by
    intro d X _ _ y
    have hz := selected_mem (d:=d) ρ y
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (climb_mem _).1)
      (mul_nonneg hz.1 (climb_mem _).1)⟩,by
    intro d u hu
    have hz := hu.select ρ
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (climb_mem _).1)
      (mul_nonneg hz.1 (climb_mem _).1)⟩

theorem Choir.covers (he : Choir ρ C) (ht : Shareable ρ p D C)
    (u : Fin d → ℝ) (hu : valid u) (hx : D d u ≤ p) :
    D d u ≤ p*(he.tool ht).tag.test d u :=
  share ht.hp (hu.select ρ) hx

end
end Linnik2.Finch.Gannet.Canopy

end

/- KatsuraCard -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

open Mulberry (Gauge)

-- Choices for a single row and length. Only the data at this length enter.
structure Ticket (d : ℕ) where
  rho : Law
  tax : Law
  sigma : Law
  field : Input
  width : ℕ → ℝ
  gauge : Gauge
  amount : ℝ
  slope : ℝ
  flat : ℝ
  net : (Fin d → ℝ) → ℝ
  pos : 0 ≤ amount
  rate : 0 ≤ slope
  floor : 0 ≤ flat
  cap : ∀ u, fair u → net u ≤ 1
  pair : ∀ u v, fair u → fair v → selected rho d u < net u → 0 < net v →
    selected rho d v < net u * selected rho d v + (1-selected rho d u) * net v →
    menuTests sigma field width gauge 0.00000009 u v

namespace Ticket
variable (T : Ticket d)

def quote := T.amount * 2.2043 + T.slope * 1.27101 + T.flat * 4.09754

def score (u : Fin d → ℝ) :=
  T.amount * T.net u + T.slope * trimmed T.tax d u + T.flat

def Works (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (K c : ℝ) :=
  T.quote ≤ c ∧ ∀ u, fair u → Fits h b K u (T.score u)

def constant (d : ℕ) (x : ℝ) (hx : 0 ≤ x) : Ticket d where
  rho := uniform
  tax := uniform
  sigma := uniform
  field := fun _ _ => 0
  width := fun _ => 0
  gauge := ⟨fun _ _ => 0,by intros; simp⟩
  amount := 0
  slope := 0
  flat := x
  net := fun _ => 0
  pos := le_rfl
  rate := le_rfl
  floor := hx
  cap := fun _ _ => zero_le_one
  pair := fun _ _ _ _ _ ht => False.elim (lt_irrefl _ ht)

instance : Inhabited (Ticket d) := ⟨constant d 0 le_rfl⟩

end Ticket

lemma Fits.more {u : Fin d → ℝ} (h₀ : Fits h b K u c) (he : c ≤ t) :
    Fits h b K u t := by
  rcases h₀ with h₀|⟨L,hl,hk,hg⟩
  · exact Or.inl (h₀.trans he)
  exact Or.inr ⟨L,hl,hk,hg.trans he⟩

end
end Linnik2.Finch.Gannet.Canopy

end

/- KatsuraThree -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

open Mulberry (Gauge)

namespace Ticket
variable (T : ∀ d, Ticket d)

def highLaw := chain (fun d => (T d).rho)
def taxLaw := chain (fun d => (T d).tax)
def screenLaw := chain (fun d => (T d).sigma)
def scanner : Gauge :=
  ⟨fun d => (T d).gauge.field d,fun d _ => (T d).gauge.unit d⟩
def ban : Clash := menuTests (screenLaw T) (fun d => (T d).field d) (fun d => (T d).width d)
  (scanner T) 0.00000009
def activeNet : Program := fun d u => if fair u then (T d).net u else 0

theorem approved : Choir (highLaw T) (ban T) :=
  Choir.trials _ _ _ _ _ (by norm_num) (by norm_num)

theorem shared : Shareable (highLaw T) 1 (activeNet T) (ban T) := by
  refine ⟨zero_lt_one,?_⟩
  intro d u v hu _ h₁ h₂ h₃
  rw [one_mul] at h₁ h₃
  have hf : fair u := by
    by_contra hx
    rw [show activeNet T d u = 0 from ite_eq_right hx] at h₁
    exact not_lt.mpr (hu.select _).1 h₁
  have hg : fair v := by
    by_contra hx
    rw [show activeNet T d v = 0 from ite_eq_right hx] at h₂
    exact lt_irrefl _ h₂
  simp only [activeNet,ite_eq_left hf,ite_eq_left hg] at h₁ h₂ h₃
  exact (T d).pair _ _ hf hg h₁ h₂ h₃

def firstTool := Choir.tool (approved T) (shared T)

lemma firstTool_le {u : Fin d → ℝ} (hu : fair u) :
    (T d).net u ≤ (firstTool T).tag.test d u := by
  have he : activeNet T d u = (T d).net u := ite_eq_left hu
  have hh := Choir.covers (approved T) (shared T) u hu.1 (he.trans_le ((T d).cap u hu))
  rw [one_mul,he] at hh
  exact hh

def tools : Fin 3 → Tool := ![firstTool T,taxTool (taxLaw T),lump]

def collection := univ.image (fun i => (tools T i).tag)

end Ticket

end
end Linnik2.Finch.Gannet.Canopy

end

/- KatsuraBlend -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

open Mulberry (Gauge)

namespace Ticket
variable (T : ∀ d, Ticket d)

theorem applyAt (hw : (T d).Works h b K c) :
    Mix d h b (collection T) K c := by
  let w : Fin 3 → ℝ := ![(T d).amount,(T d).slope,(T d).flat]
  apply pool (L:=tools T) (fun i => mem_image_of_mem (fun j => (tools T j).tag) (mem_univ i)) w
  · intro i
    fin_cases i
    · exact (T d).pos
    · exact (T d).rate
    exact (T d).floor
  · rw [Fin.sum_univ_three]
    exact hw.1
  intro u hu
  apply Fits.more (hw.2 u hu)
  rw [Fin.sum_univ_three]
  change (T d).score u ≤ (T d).amount * (firstTool T).tag.test d u +
      (T d).slope * trimmed (T d).tax d u + (T d).flat * 1
  rw [mul_one]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (firstTool_le T hu)
    (T d).pos) le_rfl) le_rfl

end Ticket

def indexAt (d : ℕ) := Function.invFun Nat.factorial d

lemma indexAt_fact (hq : 1 < q) : indexAt q.factorial = q :=
  ((Nat.factorial_inj hq).mp (Function.invFun_eq ⟨q,rfl⟩).symm).symm

end
end Linnik2.Finch.Gannet.Canopy

end

/- KatsuraPlan -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

open Mulberry (Gauge)

def TicketPlan (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (M : Accounts) (K : ℝ), 1 ≤ K ∧
    ∀ᶠ q in atTop, (𝔼 b, M.price q b) ≤ A * (𝔼 b, Briar.mass q.factorial (M.co q) b) + ε ∧
      ∀ b, ∃ T : Ticket q.factorial, T.Works (M.co q) b K (M.price q b)

theorem TicketPlan.mixed (h : TicketPlan A) : MixedPlan A := by
  intro ε hε
  obtain ⟨M,K,hK,hp⟩ := h ε hε
  refine ⟨M,K,hK,hp.mono (fun _ h => h.1),?_⟩
  intro x
  let G (q d : ℕ) (T : Ticket d) := T.Works (M.co q) (x q) K (M.price q (x q))
  let T (d : ℕ) := Classical.epsilon (G (indexAt d) d)
  refine ⟨Ticket.collection T,?_⟩
  filter_upwards [hp,eventually_gt_atTop 1] with q hq hq'
  apply Ticket.applyAt T
  change G q _ (Classical.epsilon (G (indexAt q.factorial) _))
  rw [indexAt_fact hq']
  exact Classical.epsilon_spec (hq.2 (x q))

theorem TicketPlan.frozen (h : TicketPlan A) (ha : 0 ≤ A) (hA : A < 7/8) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) := by
  obtain ⟨t,ht,he⟩ : ∃ t : ℝ, 0 < t ∧ A+t*4.09754 < 7/8 := ⟨(7/8-A)/5,by linarith,by linarith⟩
  exact (h.mixed.rates ht).frozen (by positivity) he

end
end Linnik2.Finch.Gannet.Canopy

end

/- BaobabMean -/
section
namespace Linnik2.Baobab
open Finset Real ZMod
open scoped ComplexConjugate BigOperators Classical
noncomputable section
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {d p q r n k l : ℕ} {c : ℝ}

lemma geometric (u : I → ℝ) [Nonempty I] (hu : ∀ i, 0 ≤ u i) :
    (∏ i, u i) ≤ 𝔼 i, u i ^ Fintype.card I := by
  let n := Fintype.card I
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : (∑ _ : I, (n:ℝ)⁻¹) = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hp.ne'
  have hh := Real.geom_mean_le_arith_mean_weighted univ (fun _ : I => (n:ℝ)⁻¹)
    (fun i => u i ^ n) (fun _ _ => by positivity) hw (fun i _ => pow_nonneg (hu i) _)
  have he (i : I) : (u i ^ n) ^ (n:ℝ)⁻¹ = u i := by
    rw [←Real.rpow_natCast_mul (hu i),mul_inv_cancel₀ hp.ne',Real.rpow_one]
  simp only [he,←mul_sum] at hh
  rw [expect_eq_sum_div_card,div_eq_inv_mul]
  exact hh

omit [Fintype I] in
lemma sum_product [NeZero k] {z : I → B → ℂ}
    (h : ∀ i, (∑ b, ‖z i b‖^(2*k)) ≤ c) (v : Fin k → I) :
    (∑ b, ‖∏ i, z (v i) b‖^2) ≤ c := by
  have hh (b : B) :
      ‖∏ i, z (v i) b‖^2 ≤ 𝔼 i, ‖z (v i) b‖^(2*k) := by
    rw [norm_prod,←prod_pow]
    simpa only [Fintype.card_fin,←pow_mul] using
      geometric (fun i => ‖z (v i) b‖^2) (fun _ => sq_nonneg _)
  refine (sum_le_sum fun b _ => hh b).trans ?_
  rw [←expect_sum_comm]
  exact expect_le univ_nonempty fun i _ => h (v i)

end
end Linnik2.Baobab

end

/- BaobabWave -/
section
namespace Linnik2.Baobab
open Finset Real ZMod
open scoped ComplexConjugate BigOperators Classical
noncomputable section
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {d p q r n k l : ℕ} {c : ℝ}

variable [NeZero q]

lemma cross (a b : ZMod q) :
    (∑ x : ZMod q, stdAddChar (x*a) * conj (stdAddChar (x*b))) =
      if a=b then (q:ℂ) else 0 := by
  simp_rw [←Spectral.char_neg,←AddChar.map_add_eq_mul,←sub_eq_add_neg,←mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card]
  simp [sub_eq_zero]

def wave (a : I → ZMod q) (f : I → ℂ) (x : ZMod q) :=
  ∑ i, f i * stdAddChar (x * a i)

lemma identity (a : I → ZMod q) (f : I → ℂ) :
    (∑ x, ‖wave a f x‖^2) =
      ∑ i, ∑ j, if a i = a j then (f i * conj (f j)).re * q else 0 := by
  have he : ((∑ x, ‖wave a f x‖^2 : ℝ) : ℂ) =
      ∑ i, ∑ j, f i * conj (f j) * (if a i = a j then (q:ℂ) else 0) := by
    simp only [Complex.ofReal_sum,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,wave,
      map_sum,map_mul,sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [mul_mul_mul_comm (f i),←mul_sum,cross]
  apply_fun Complex.re at he
  simpa only [Complex.ofReal_re,Complex.re_sum,mul_ite,mul_zero,
    apply_ite Complex.re,Complex.zero_re,Complex.mul_re,Complex.natCast_re,
      Complex.natCast_im,sub_zero] using he

lemma bilinear (f g : B → ℂ) (hf : (∑ b, ‖f b‖^2) ≤ c)
    (hg : (∑ b, ‖g b‖^2) ≤ c) :
    (∑ b, (f b * conj (g b)).re) ≤ c := by
  have hp (b : B) :
      (f b * conj (g b)).re ≤ (‖f b‖^2+‖g b‖^2)/2 := by
    refine Complex.re_le_norm _ |>.trans ?_
    rw [norm_mul,Complex.norm_conj]
    linarith only [sq_nonneg (‖f b‖ - ‖g b‖)]
  refine (sum_le_sum fun b _ => hp b).trans ?_
  rw [←sum_div,sum_add_distrib]
  linarith only [hf,hg]

end
end Linnik2.Baobab

end

/- BaobabMoment -/
section
namespace Linnik2.Baobab
open Finset Real ZMod
open scoped ComplexConjugate BigOperators Classical
noncomputable section
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {d p q r n k l : ℕ} {c : ℝ}

variable [NeZero q] (a : I → ZMod q) (z : I → B → ℂ)

lemma two (h : ∀ i, (∑ b, ‖z i b‖^2) ≤ c) :
    (∑ b, ∑ x, ‖wave a (fun i => z i b) x‖^2) ≤
      c * ∑ x, ‖wave a (fun _ => 1) x‖^2 := by
  simp only [identity,map_one,mul_one,Complex.one_re,one_mul,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases h' : a i = a j
  · simp only [ite_eq_left h',←sum_mul]
    exact mul_le_mul_of_nonneg_right (bilinear _ _ (h i) (h j)) (by positivity)
  simp [h']

def location (k : ℕ) (v : Fin k → I) := ∑ i, a (v i)

lemma power (f : I → ℂ) (x : ZMod q) (k : ℕ) :
    wave a f x ^ k = wave (location a k) (fun v => ∏ i, f (v i)) x := by
  have ht := Fintype.prod_sum (fun (_ : Fin k) i => f i * stdAddChar (x*a i))
  simpa only [wave,prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,
    location,mul_sum,Orbit.char_total] using ht

theorem bound [NeZero k] (h : ∀ i, (∑ b, ‖z i b‖^(2*k)) ≤ c) :
    (∑ b, ∑ x, ‖wave a (fun i => z i b) x‖^(2*k)) ≤
      c * ∑ x, ‖wave a (fun _ => 1) x‖^(2*k) := by
  have ht := two (location a k) (fun v b => ∏ i, z (v i) b) (sum_product h)
  rw [Nat.mul_comm 2 k]
  simpa only [pow_mul,←norm_pow,power,prod_const_one] using
    (show (∑ b, ∑ x, ‖wave (location a k) (fun v => ∏ i, z (v i) b) x‖^2)
      ≤ c * ∑ x, ‖wave (location a k) (fun _ => 1) x‖^2 from ht)

end
end Linnik2.Baobab

end

/- BaobabCRT -/
section
namespace Linnik2.Baobab
open Finset Real ZMod
open scoped ComplexConjugate BigOperators Classical
noncomputable section
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {d p q r n k l : ℕ} {c : ℝ}

open GBLin GBLin.Alias GBLin.AliasPack GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable [NeZero r] [NeZero p]

def mix (w : ZMod p × ZMod r) : ZMod (r*p) :=
  w.2.val * (p:ZMod (r*p)) + w.1.val * (r:ZMod (r*p))

lemma mix_inj (h : r.Coprime p) : Function.Injective (mix (p:=p) (r:=r)) := by
  intro u v e
  have a := congrArg (ZMod.castHom (dvd_mul_right r p) (ZMod r)) e
  have b := congrArg (ZMod.castHom (dvd_mul_left p r) (ZMod p)) e
  simp only [mix,map_add,map_mul,map_natCast,ZMod.natCast_self,ZMod.natCast_zmod_val,
    mul_zero,zero_add,add_zero] at a b
  exact Prod.ext (((ZMod.isUnit_iff_coprime _ _).mpr h).mul_right_cancel b)
    (((ZMod.isUnit_iff_coprime _ _).mpr h.symm).mul_right_cancel a)

def dual (h : r.Coprime p) : ZMod p × ZMod r ≃ ZMod (r*p) :=
  Equiv.ofBijective mix ((Fintype.bijective_iff_injective_and_card mix).mpr
    ⟨mix_inj h,by simp [Nat.mul_comm]⟩)

lemma show_char (x y : ℕ) :
    stdAddChar ((x:ZMod r)*(y:ZMod r)) = phase ((x:ℝ)*y/r) := by
  have he : (x:ZMod r)*(y:ZMod r) = (((x:ℤ)*y : ℤ) : ZMod r) := by push_cast;rfl
  rw [he,ZMod.stdAddChar_coe,phase]
  push_cast
  congr 1
  ring

lemma mix_eval (w : ZMod p × ZMod r) (m : ℕ) :
    stdAddChar (mix w * (m:ZMod (r*p))) =
    stdAddChar (w.2 * (m:ZMod r)) * stdAddChar (w.1 * (m:ZMod p)) := by
  have he : mix w = ((w.2.val*p+w.1.val*r : ℕ) : ZMod (r*p)) := by
    simp [mix]
  have hh (q : ℕ) [NeZero q] (u : ZMod q) :
      stdAddChar (u*(m:ZMod q)) = phase ((u.val:ℝ)*m/q) := by
    simpa only [ZMod.natCast_zmod_val] using (show_char (r:=q) u.val m)
  rw [he,show_char,hh,hh,phase,phase,phase,←Complex.exp_add]
  push_cast
  congr 1
  have h₁ : (r:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have h₂ : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

end
end Linnik2.Baobab

end

/- BaobabSpectrum -/
section
namespace Linnik2.Baobab
open Finset Real ZMod
open scoped ComplexConjugate BigOperators Classical
noncomputable section
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {d p q r n k l : ℕ} {c : ℝ}

open GBLin GBLin.Alias GBLin.AliasPack GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable [NeZero r] [NeZero p]

open Arcade (spark spark_mean)

def trace (d : ℕ) (x : ZMod r) :=
  𝔼 i : Fin d, stdAddChar (x * spark i)

lemma trace_eq [NeZero d] (ho : Odd r) (ht : 2^d ≡ 1 [MOD r]) (a : ℕ) :
    trace d (a:ZMod r) = oddOrbitLimit r a := by
  rw [←spark_mean (Q:=r) (dvd_refl r) ho ht]
  unfold trace
  refine expect_congr rfl fun i _ => ?_
  rw [slotChar_std (dvd_refl r)]
  simp only [spark,map_pow,map_ofNat]

lemma spectrum [NeZero d] (ho : Odd r) (ht : 2^d ≡ 1 [MOD r]) (k : ℕ) :
    raw r k = ∑ x : ZMod r, ‖trace d x‖^(2*k) := by
  refine sum_bij' (fun a _ => (a:ZMod r)) (fun a _ => a.val)
    (fun _ _ => mem_univ _) (fun a _ => mem_range.mpr a.val_lt) ?_ ?_ ?_
  · exact fun a h => ZMod.val_natCast_of_lt (mem_range.mp h)
  · exact fun a _ => ZMod.natCast_zmod_val a
  intro a _
  rw [trace_eq ho ht]

omit [NeZero r] in
lemma multiple (ht : 2^d ≡ 1 [MOD r]) (i : Fin d) (j : Fin l) :
    spark (Q:=r) (finProdFinEquiv (j,i)) = spark i := by
  have he : (2:ZMod r)^d = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff ..).mpr ht
  change (2:ZMod r)^(i.val + d*j.val + 1) = (2:ZMod r)^(i.val+1)
  rw [add_right_comm,pow_add,pow_mul,he,one_pow,mul_one]

def step (d l : ℕ) (y : ZMod p) := 𝔼 j : Fin l, stdAddChar (y * 2^(d*j.val))

lemma product (ht : 2^d ≡ 1 [MOD r]) (w : ZMod p × ZMod r) (l : ℕ) :
    trace (l*d) (mix w) = 𝔼 i : Fin d, step d l (w.1*spark i) *
      stdAddChar (w.2*spark i) := by
  let char := fun i : Fin (l*d) => stdAddChar (mix w * spark i)
  refine ((Fintype.expect_equiv finProdFinEquiv
    (fun x : Fin l × Fin d => char (finProdFinEquiv x)) char (fun _ => rfl)).symm).trans ?_
  rw [←univ_product_univ,expect_product,expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [step,expect_mul]
  refine expect_congr rfl fun j _ => ?_
  have e := mix_eval w (2^((finProdFinEquiv (j,i)).val+1))
  simp only [Nat.cast_pow,Nat.cast_ofNat] at e
  change stdAddChar (mix w * spark (finProdFinEquiv (j,i))) =
    stdAddChar (w.2 * spark (finProdFinEquiv (j,i))) *
    stdAddChar (w.1 * spark (finProdFinEquiv (j,i))) at e
  have ep : spark (Q:=p) (finProdFinEquiv (j,i)) = spark i * 2^(d*j.val) := by
    change (2:ZMod p) ^ (i.val+d*j.val+1) = 2^(i.val+1)*2^(d*j.val)
    rw [add_right_comm,pow_add]
  unfold char
  rw [e,multiple ht,ep,mul_comm,←mul_assoc]

end
end Linnik2.Baobab

end

/- BaobabFactor -/
section
namespace Linnik2.Baobab
open Finset Real ZMod
open scoped ComplexConjugate BigOperators Classical
noncomputable section
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {d p q r n k l : ℕ} {c : ℝ}

open GBLin GBLin.Alias GBLin.AliasPack GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable [NeZero r] [NeZero p]

open Arcade (spark)

theorem average [NeZero k] (a : I → ZMod r) (z : I → B → ℂ)
    (h : ∀ i, (∑ b, ‖z i b‖^(2*k)) ≤ c) :
    (∑ b, ∑ x, ‖𝔼 i, z i b * stdAddChar (x*a i)‖^(2*k)) ≤
      c * ∑ x, ‖𝔼 i, stdAddChar (x*a i)‖^(2*k) := by
  have hh := div_le_div_of_nonneg_right (bound a z h)
    (show 0 ≤ (Fintype.card I:ℝ)^(2*k) by positivity)
  simpa only [wave,expect_eq_sum_div_card,card_univ,norm_div,Complex.norm_natCast,
    div_pow,one_mul,←sum_div,←mul_div_assoc] using hh

def localMoment (p d l k : ℕ) [NeZero p] := ∑ y : ZMod p, ‖step d l y‖^(2*k)

omit [NeZero r] in
lemma scaled (hp : Odd p) (i : Fin d) (l k : ℕ) :
    (∑ y : ZMod p, ‖step d l (y*spark i)‖^(2*k)) = localMoment p d l k := by
  have hs : IsUnit (spark (Q:=p) i) := by
    have ht := (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr hp)
    simpa only [spark,Nat.cast_ofNat] using ht.pow (i.val+1)
  exact Equiv.sum_comp hs.unit.mulRight (fun y => ‖step d l y‖^(2*k))

theorem factor [NeZero d] [NeZero l] [NeZero k] (ho : Odd r) (hp : Odd p)
    (hc : r.Coprime p) (ht : 2^d ≡ 1 [MOD r]) (he : 2^(l*d) ≡ 1 [MOD r*p]) :
    raw (r*p) k ≤ localMoment p d l k * raw r k := by
  rw [spectrum (ho.mul hp) he,spectrum ho ht,←Equiv.sum_comp (dual hc),Fintype.sum_prod_type]
  simp only [dual,Equiv.ofBijective_apply,product ht]
  exact average (fun i : Fin d => spark (Q:=r) i)
    (fun i y => step d l (y*spark i)) (fun i => (scaled hp i l k).le)

end
end Linnik2.Baobab

end

/- BaobabRefine -/
section
namespace Linnik2.Baobab
open Finset Real ZMod
open scoped ComplexConjugate BigOperators Classical
noncomputable section
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {d p q r n k l : ℕ} {c : ℝ}

open GBLin GBLin.Alias GBLin.AliasPack GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable [NeZero r] [NeZero p]

omit [NeZero r] [NeZero p] in
lemma raw_part (ho : Odd r) (hp : Odd p) (h : 1 < p) (k : ℕ) :
    raw r k + prim (r*p) k ≤ raw (r*p) k := by
  rw [raw_eq_sum ho,raw_eq_sum (ho.mul hp)]
  have hx : r*p ∉ r.divisors := by
    intro hx
    exact not_le.mpr (by simpa using Nat.mul_lt_mul_of_pos_left h ho.pos)
      (Nat.le_of_dvd ho.pos (Nat.dvd_of_mem_divisors hx))
  rw [add_comm,←sum_insert (f:=fun d => prim d k) hx]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => prim_nonneg i k)
  intro i hi
  rcases mem_insert.mp hi with e|e
  · rw [e];exact Nat.mem_divisors.mpr ⟨dvd_refl _,(ho.mul hp).pos.ne'⟩
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors e).trans (dvd_mul_right r p),
    (ho.mul hp).pos.ne'⟩

lemma period {d r : ℕ} (hh : orderOf (2:ZMod r) = d) : 2^d ≡ 1 [MOD r] := by
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,←hh]
  exact pow_orderOf_eq_one _

theorem projection [NeZero d] [NeZero l] [NeZero k]
    (ho : Odd r) (hp : Odd p) (hc : r.Coprime p) (h : 1 < p)
    (ht : orderOf (2:ZMod r) = d)
    (he : orderOf (2:ZMod (r*p)) = l*d) :
    prim (r*p) k ≤ (localMoment p d l k - 1) * raw r k := by
  have hb := factor (k:=k) ho hp hc (period ht) (period he)
  linarith only [hb,raw_part ho hp h k]

end
end Linnik2.Baobab

end

/- BaobabPower -/
section
namespace Linnik2.Baobab
open Finset Real ZMod
open scoped ComplexConjugate BigOperators Classical
noncomputable section
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {d p q r n k l : ℕ} {c : ℝ}

open GBLin GBLin.Alias GBLin.AliasPack GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable [NeZero r] [NeZero p]

variable [NeZero l]
def stepAt (p d : ℕ) (i : Fin l) := (2:ZMod p)^(d*i.val)

omit [NeZero l] [NeZero p] in
lemma step_inj (he : orderOf ((2:ZMod p)^d) = l) :
    Function.Injective (stepAt (l:=l) p d) := by
  intro i j heq
  simp only [stepAt,pow_mul] at heq
  exact Fin.ext (pow_injOn_Iio_orderOf (x:=(2:ZMod p)^d)
    (i.isLt.trans_eq he.symm) (j.isLt.trans_eq he.symm) heq)

lemma step_first (he : orderOf ((2:ZMod p)^d) = l) :
    localMoment p d l 1 = (p:ℝ)/l := by
  let s := stepAt (l:=l) p d
  have heq (y : ZMod p) : step d l y = wave s (fun _ => 1) y / l := by
    simp only [s,stepAt,step,wave,one_mul,expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  unfold localMoment
  simp only [heq,mul_one,norm_div,Complex.norm_natCast,div_pow]
  rw [←sum_div,identity]
  have hi : Function.Injective s := step_inj he
  simp only [hi.eq_iff,map_one,mul_one,Complex.one_re,one_mul,sum_ite_eq,mem_univ,ite_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  field_simp

lemma step_move (he : orderOf ((2:ZMod p)^d) = l) (y : ZMod p) (j : Fin l) :
    step d l (y*stepAt p d j) = step d l y := by
  have hh : ((2:ZMod p)^d)^l = 1 := he ▸ pow_orderOf_eq_one _
  have hg (m : ℕ) : ((2:ZMod p)^d)^(m % l) = ((2:ZMod p)^d)^m := by
    conv_rhs => rw [←Nat.mod_add_div m l]
    rw [pow_add,pow_mul,hh,one_pow,mul_one]
  unfold step
  refine Fintype.expect_equiv (Equiv.addLeft j) _ _ fun i => ?_
  change stdAddChar (y*stepAt p d j * 2^(d*i.val)) =
    stdAddChar (y * 2^(d*((j.val+i.val) % l)))
  simp only [stepAt,pow_mul,mul_assoc,←pow_add,hg]

lemma step_zero (d : ℕ) : step d l (0:ZMod p) = 1 := by
  simp [step,expect_const univ_nonempty]

end
end Linnik2.Baobab

end

/- BaobabPoint -/
section
namespace Linnik2.Baobab
open Finset Real ZMod
open scoped ComplexConjugate BigOperators Classical
noncomputable section
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {d p q r n k l : ℕ} {c : ℝ}

open GBLin GBLin.Alias GBLin.AliasPack GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable [NeZero r] [NeZero p]

variable [NeZero l]
lemma removed (k : ℕ) :
    ∑ y ∈ univ.erase (0 : ZMod p), ‖step d l y‖^(2*k) = localMoment p d l k - 1 := by
  rw [eq_sub_iff_add_eq,localMoment,←add_sum_erase univ _ (mem_univ (0:ZMod p)),
    step_zero,norm_one,one_pow,add_comm]

lemma point [Fact p.Prime] (hp : Odd p) (he : orderOf ((2:ZMod p)^d) = l)
    {y : ZMod p} (hy : y ≠ 0) :
    ‖step d l y‖^2 ≤ ((p:ℝ)-l)/l^2 := by
  have hh : (2:ZMod p) ≠ 0 := by
    have hu := (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr hp)
    simpa only [Nat.cast_ofNat] using hu.ne_zero
  let z (i : Fin l) := y*stepAt p d i
  have hu : univ.image z ⊆ univ.erase (0:ZMod p) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨mul_ne_zero hy (pow_ne_zero _ hh),mem_univ _⟩
  have hi : Function.Injective z :=
    fun _ _ h => step_inj he (mul_left_cancel₀ hy h)
  have hk := sum_le_sum_of_subset_of_nonneg (f:=fun x => ‖step d l x‖^(2*1)) hu
    (fun _ _ _ => by positivity)
  rw [removed,step_first he,sum_image hi.injOn] at hk
  simp only [z,step_move he,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hk
  have hl : 0 < (l:ℝ) := by exact_mod_cast NeZero.pos l
  field_simp at hk ⊢
  linarith only [hk]

lemma local_bound [Fact p.Prime] (hp : Odd p) (he : orderOf ((2:ZMod p)^d) = l)
    (j : ℕ) :
    localMoment p d l (j+1) - 1 ≤ ((p:ℝ)/l - 1) * (((p:ℝ)-l)/l^2)^j := by
  rw [←removed,←step_first he,←removed, sum_mul]
  apply sum_le_sum
  intro y hy
  rw [pow_mul,pow_succ',mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
    (point hp he (mem_erase.mp hy).1) _) (sq_nonneg _)

end
end Linnik2.Baobab

end

/- BaobabLength -/
section
namespace Linnik2.Baobab
open Finset Real ZMod
open scoped ComplexConjugate BigOperators Classical
noncomputable section
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {d p q r n k l : ℕ} {c : ℝ}

open GBLin GBLin.Alias GBLin.AliasPack GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable [NeZero r] [NeZero p]

lemma mod_eq {q a : ℕ} :
    2^a ≡ 1 [MOD q] ↔ (2:ZMod q)^a = 1 := by
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]

omit [NeZero p] [NeZero r] in
lemma length [NeZero d] (hc : r.Coprime p)
    (ht : orderOf (2:ZMod r) = d)
    (he : orderOf (2:ZMod (r*p)) = l*d) :
    orderOf ((2:ZMod p)^d) = l := by
  let g := orderOf ((2:ZMod p)^d)
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    have hz := ((Nat.modEq_and_modEq_iff_modEq_mul hc).mpr (period he)).2
    rw [Nat.mul_comm,mod_eq,pow_mul] at hz
    exact hz
  change l ∣ g
  apply Nat.dvd_of_mul_dvd_mul_right (NeZero.pos d)
  rw [←he]
  apply orderOf_dvd_of_pow_eq_one
  rw [←mod_eq,←Nat.modEq_and_modEq_iff_modEq_mul hc,mod_eq,mod_eq,Nat.mul_comm,
    pow_mul,pow_mul]
  rw [(mod_eq.mp (period ht)),one_pow]
  exact ⟨rfl,pow_orderOf_eq_one _⟩

theorem formula [NeZero d] [NeZero l] [Fact p.Prime]
    (ho : Odd r) (hp : Odd p) (hc : r.Coprime p)
    (ht : orderOf (2:ZMod r) = d)
    (he : orderOf (2:ZMod (r*p)) = l*d) (j : ℕ) :
    prim (r*p) (j+1) ≤ (((p:ℝ)/l-1)*(((p:ℝ)-l)/l^2)^j) * raw r (j+1) := by
  refine (projection ho hp hc (Nat.Prime.one_lt (Fact.out : p.Prime)) ht he).trans ?_
  exact mul_le_mul_of_nonneg_right (local_bound hp (length hc ht he) j)
    (sum_nonneg fun _ _ => by positivity)

end
end Linnik2.Baobab

end

/- BaobabNormal -/
section
namespace Linnik2.Baobab
open Finset Real ZMod
open scoped ComplexConjugate BigOperators Classical
noncomputable section
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {d p q r n k l : ℕ} {c : ℝ}

open GBLin GBLin.Alias GBLin.AliasPack GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable [NeZero r] [NeZero p]

open GBLin.Alias.Mid
theorem gain [NeZero l] [Fact p.Prime]
    (ho : Odd r) (hp : Odd p) (hc : r.Coprime p)
    (he : tailOrder (r*p) = l * tailOrder r)
    (hj : 1 ≤ k) (hk : k ≤ 2) {v : ℕ} (hv : v ∣ r) :
    (tailOrder (r*p):ℝ) * (prim (r*p) (k+1) / (r*p:ℝ)) ≤
      (proj v (k+1):ℝ)/10^9 * (1-(l:ℝ)/p) * (((p:ℝ)-l)/l^2)^k := by
  have h₁ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h₂ : (0:ℝ) < r := Nat.cast_pos.mpr ho.pos
  have h₃ : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have : NeZero (tailOrder r) := ⟨(tailOrder_pos ho).ne'⟩
  have hm := formula ho hp hc (d:=tailOrder r) rfl he k
  have hh := tail_raw_reduction_pow ho hv k
  have ha := proj_bound (ho.of_dvd_nat hv) (show 2 ≤ k+1 by omega) (by omega)
  have hh' : (tailOrder r:ℝ) * (raw r (k+1) / r) ≤ (proj v (k+1):ℝ)/10^9 :=
    hh.trans ha
  have hl : (l:ℝ) ≤ p := by
    have hg := step_inj (length (d:=tailOrder r) hc rfl he)
    have hf := Fintype.card_le_of_injective _ hg
    rw [Fintype.card_fin,ZMod.card] at hf
    exact_mod_cast hf
  have hq := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hm (mul_pos h₂ h₁).le)
    (Nat.cast_nonneg (α:=ℝ) (tailOrder (r*p)))
  refine hq.trans ?_
  rw [he,Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh' (sub_nonneg.mpr ((div_le_one h₁).mpr hl)))
    (pow_nonneg (div_nonneg (sub_nonneg.mpr hl) (sq_nonneg _)) _))
  field_simp

end
end Linnik2.Baobab

end

/- RedwoodErase -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)

def localize (t : (ZMod p)ˣ) (x : ZMod p) : ZMod p :=
  if x = 0 then 0 else t.val

def erase (t : w.Space) (x : Keys w) : Keys w :=
  fun q => localize (t q) (x q)

def scale (t : w.Space) : Equiv.Perm (Keys w) where
  toFun x := fun q => (t q).val * x q
  invFun x := fun q => ((t q)⁻¹).val * x q
  left_inv x := by ext q;simp [←mul_assoc]
  right_inv x := by ext q;simp [←mul_assoc]

omit [NeZero p] in
lemma choose_unit (hp : p.Prime) (x : ZMod p) :
    ∃ u : (ZMod p)ˣ, ∀ t : (ZMod p)ˣ, localize (t*u) x = t.val*x := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : x=0
  · exact ⟨1,fun _ => by simp [localize,h]⟩
  exact ⟨(isUnit_iff_ne_zero.mpr h).unit, fun t => by simp [localize,h]⟩

lemma integrate (f : Keys w → ℝ) :
    (𝔼 t, 𝔼 x, f (erase w t x)) = 𝔼 x, f x := by
  have h (x : Keys w) : (𝔼 t, f (erase w t x)) = 𝔼 t, f (scale w t x) := by
    choose u hu using fun q : w.primes => choose_unit (w.prop _ q.property) (x q)
    symm
    refine Fintype.expect_equiv (Equiv.mulRight u) _ _ fun t => ?_
    exact congrArg f (funext fun q => (hu q (t q)).symm)
  rw [expect_comm]
  simp only [h]
  rw [expect_comm]
  have e (t : w.Space) : (𝔼 x, f (scale w t x)) = 𝔼 x, f x :=
    Fintype.expect_equiv (scale w t) _ _ fun _ => rfl
  simp only [e,expect_const univ_nonempty]

end
end Linnik2.Redwood

end

/- RedwoodProject -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)

def project (f : Keys w → ℝ) (t : w.Space) := 𝔼 x, f (erase w t x)

lemma contraction (f : Keys w → ℝ) :
    (𝔼 t, project w f t ^ 2) ≤ 𝔼 x, f x^2 := by
  rw [←integrate w (fun x => f x^2)]
  refine expect_le_expect fun t _ => ?_
  have h := expect_mul_sq_le_sq_mul_sq univ (fun x => f (erase w t x)) (fun _ => (1:ℝ))
  simpa only [project,mul_one,one_pow,expect_const univ_nonempty] using h

lemma project_nonneg {f : Keys w → ℝ} (h : ∀ x, 0 ≤ f x) (t : w.Space) :
    0 ≤ project w f t := expect_nonneg fun _ _ => h _

lemma combined (F : I → Keys w → ℝ) (g : I → ℝ) (c : ℝ) :
    (𝔼 t, ((𝔼 i, g i * project w (F i) t)-c)^2) ≤
      𝔼 x, ((𝔼 i, g i * F i x)-c)^2 := by
  have he (t : w.Space) :
      (𝔼 i, g i * project w (F i) t) - c =
      project w (fun x => (𝔼 i, g i * F i x) - c) t := by
    simp only [project,mul_expect,expect_sub_distrib,expect_const univ_nonempty]
    rw [expect_comm]
  simp only [he]
  exact contraction ..

end
end Linnik2.Redwood

end

/- RedwoodSingle -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)

omit [NeZero p] in
lemma simple_nn (hp : p.Prime) (x : ZMod p) : 0 ≤ simple p x := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold simple
  split
  · exact le_rfl
  exact div_nonneg (Nat.cast_nonneg _) (by linarith only [h])

lemma zero_mean (hp : p.Prime) (t : (ZMod p)ˣ) :
    (𝔼 x, simple p (localize t x)) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  let r : ℝ := (p:ℝ)/(p-1)
  have hs (x : ZMod p) : simple p (localize t x) = r - if x = 0 then r else 0 := by
    by_cases hx : x = 0 <;> simp [localize,hx,simple,Units.ne_zero t,r]
  simp only [hs,expect_eq_sum_div_card,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  unfold r
  have hp' : (0:ℝ) < p := by linarith only [h]
  have h1 : (0:ℝ) < p-1 := by linarith only [h]
  field_simp

lemma compare (hp : p.Prime) (t : (ZMod p)ˣ) (u : ZMod p) :
    crop p t u ≤ 𝔼 x, simple p (u+localize t x) := by
  by_cases hu : u=0
  · simp only [hu,crop,ite_true,zero_add,zero_mean hp]
    exact (level_range hp).2
  rw [crop,ite_eq_right hu]
  refine le_expect univ_nonempty fun x _ => ?_
  unfold localize
  split
  · by_cases hv : u+t.val = 0
    · rw [hv,simple,ite_eq_left rfl]
      exact simple_nn hp _
    simp only [simple,add_zero,ite_eq_right hu,ite_eq_right hv,le_refl]
  exact le_rfl

end
end Linnik2.Redwood

end

/- RedwoodProduct -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)

def full (u x : Keys w) := ∏ q : w.primes, simple q.val (u q+x q)
def diluted (t : w.Space) (u : Keys w) := project w (full w u) t

lemma product_mean [DecidableEq J] {L : J → Type} [∀ j, Fintype (L j)] (f : ∀ j, L j → ℝ) :
    (𝔼 v : ∀ j, L j, ∏ j, f j (v j)) = ∏ j, 𝔼 t, f j t := by
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_pi,Nat.cast_prod,
    prod_div_distrib,Fintype.prod_sum]

theorem floor (t : w.Space) (u : Keys w) : clipped w t u ≤ diluted w t u := by
  simp only [clipped,diluted,project,full,erase]
  rw [product_mean (L:=fun q : w.primes => ZMod q.val)
    (fun q x => simple q.val (u q+localize (t q) x))]
  exact Finset.prod_le_prod₀ (fun q _ => crop_nn (w.prop _ q.property) _ _)
    fun q _ => compare (w.prop _ q.property) _ _

lemma diluted_nn (t : w.Space) (u : Keys w) : 0 ≤ diluted w t u :=
  (bounds w t u).1.trans (floor w t u)

def loss (t : w.Space) (u : Keys w) := natural w t u - clipped w t u

theorem survive (t : w.Space) (u : Keys w) {s : ℝ} (h : s ∈ Set.Icc (0:ℝ) 1) :
    natural w t u*s ≤ diluted w t u*s+loss w t u := by
  have ht := mul_le_mul_of_nonneg_right (floor w t u) h.1
  have he := mul_le_of_le_one_right (sub_nonneg.mpr (bounds w t u).2) h.2
  unfold loss
  linarith only [ht,he]

end
end Linnik2.Redwood

end

/- RedwoodAverage -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)

lemma simple_avg (hp : p.Prime) (u : ZMod p) :
    (𝔼 x, simple p (u+x)) = 1 := by
  refine (Fintype.expect_equiv (Equiv.addLeft u) _ _ ?_).trans (zero_mean hp 1)
  intro x
  let : Fact p.Prime := ⟨hp⟩
  change simple p (u+x) = simple p (localize 1 (u+x))
  by_cases h : u+x=0 <;> simp [localize,simple,h]

lemma full_one (u : Keys w) : (𝔼 x, full w u x) = 1 := by
  rw [show (fun x => full w u x) = (fun x => ∏ q : w.primes, simple q.val (u q+x q)) by rfl,
    product_mean (L:=fun q : w.primes => ZMod q.val) (fun q x => simple q.val (u q+x))]
  exact prod_eq_one fun q _ => simple_avg (w.prop _ q.property) _

lemma diluted_one (u : Keys w) : (𝔼 t, diluted w t u) = 1 :=
  (integrate w (full w u)).trans (full_one ..)

lemma loss_nn (t : w.Space) (u : Keys w) : 0 ≤ loss w t u :=
  sub_nonneg.mpr (bounds w t u).2

lemma average_loss (u : Keys w) :
    (𝔼 t, loss w t u) = gross w u - center w := by
  simp only [loss,expect_sub_distrib,natural_mean,clipped_mean]

end
end Linnik2.Redwood

end

/- RedwoodPanel -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)

variable (d : I → Keys w) (k : I → ℝ)

def amount (t : w.Space) := 𝔼 i, k i*loss w t (d i)

theorem toll (hk : ∀ i, 0 ≤ k i) (t : w.Space) {s : I → ℝ}
    (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 i, k i*natural w t (d i)*s i) ≤
      (𝔼 i, k i*diluted w t (d i)*s i) + amount w d k t := by
  rw [amount,←expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  rw [mul_assoc,mul_assoc,←mul_add]
  exact mul_le_mul_of_nonneg_left (survive w t _ (hs i)) (hk i)

lemma amount_mean :
    (𝔼 t, amount w d k t) = (𝔼 i, k i * gross w (d i)) - (𝔼 i, k i)*center w := by
  unfold amount
  rw [expect_comm]
  simp only [←mul_expect,average_loss,mul_sub,expect_sub_distrib,←expect_mul]

theorem mean : (𝔼 t, 𝔼 i, k i*diluted w t (d i)) = 𝔼 i, k i := by
  rw [expect_comm]
  simp only [←mul_expect,diluted_one,mul_one]

theorem variance (c : ℝ) :
    (𝔼 t, ((𝔼 i, k i*diluted w t (d i))-c)^2) ≤
       𝔼 x, ((𝔼 i, k i*full w (d i) x)-c)^2 :=
  combined w (fun i => full w (d i)) k c

end
end Linnik2.Redwood

end

/- BalsamClip -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

def dot (x y : I → ℝ) := 𝔼 i, x i * y i

def gap (x y : I → ℝ) := 𝔼 i, (x i - y i) ^ 2

lemma dot_self (x : I → ℝ) : dot x x = 𝔼 i, x i ^ 2 := by simp only [dot,sq]
lemma dot_symm (x y : I → ℝ) : dot x y = dot y x := by simp only [dot,mul_comm]
lemma dot_nonneg (x : I → ℝ) : 0 ≤ dot x x := by
  rw [dot_self]
  exact expect_nonneg fun i _ => sq_nonneg _

lemma dot_scaled (x : I → ℝ) (s : ℝ) :
    dot (fun i => s*x i) (fun i => s*x i) = s^2 * dot x x := by
  simp only [dot_self,mul_pow,←mul_expect]

lemma gap_scaled (x y : I → ℝ) (s : ℝ) :
    gap x (fun i => s*y i) = dot x x + s^2 * dot y y - 2*s*dot x y := by
  simp only [gap,sub_sq,mul_pow,expect_sub_distrib,expect_add_distrib,←mul_expect,
    mul_left_comm (x _) s, mul_assoc, dot]
  simp only [sq,mul_assoc]
  ring

lemma gap_eq (x y : I → ℝ) :
    gap x y = dot x x + dot y y - 2*dot x y := by
  simpa using gap_scaled x y 1

lemma clip {x : I → ℝ} (hx : dot x x ≤ 1) (y : I → ℝ) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, dot (fun i => s*y i) (fun i => s*y i) ≤ 1 ∧
      gap x (fun i => s*y i) ≤ gap x y := by
  rcases le_or_gt (dot y y) 1 with hy|hy
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simpa,by simp⟩
  let h := √(dot y y)
  have he : h^2 = dot y y := sq_sqrt (dot_nonneg y)
  have hm : 1 < h := by
    by_contra! hh
    exact hy.not_ge (he ▸ pow_le_one₀ (Real.sqrt_nonneg _) hh (n:=2))
  have hp : 0 < h := zero_lt_one.trans hm
  have ht : dot x y ≤ h := by
    apply le_of_sq_le_sq _ hp.le
    rw [he]
    unfold dot
    have hq := expect_mul_sq_le_sq_mul_sq univ x y
    rw [←dot_self,←dot_self] at hq
    exact hq.trans (mul_le_of_le_one_left (dot_nonneg _) hx)
  refine ⟨h⁻¹,⟨by positivity,inv_le_one_of_one_le₀ hm.le⟩,?_,?_⟩
  · rw [dot_scaled,←he,inv_pow,inv_mul_cancel₀ (by positivity)]
  rw [gap_scaled,gap_eq,←he,inv_pow,inv_mul_cancel₀ (by positivity)]
  have ha : 0 ≤ (h-1)*(h-dot x y) :=
    mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr ht)
  field_simp
  linarith only [ha,mul_nonneg hp.le (sq_nonneg (h-1))]

end
end Linnik2.Balsam

end

/- BalsamGreedy -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {x y z : I → ℝ}

lemma gap_step (x y z : I → ℝ) (t : ℝ) :
    gap x (fun i => y i + t*z i) =
      gap x y - 2*t*(dot x z - dot y z) + t^2*dot z z := by
  have ht (i : I) :
      (x i - (y i + t*z i))^2 = (x i-y i)^2 - 2*t*(x i*z i-y i*z i)+t^2*(z i*z i) := by
    ring
  simp only [gap,dot,ht,expect_add_distrib,expect_sub_distrib,←mul_expect]

lemma improve (hx : dot x x ≤ 1) (hz : dot z z ≤ 1)
    (he : ε < |dot x z - dot y z|) (hp : 0 < ε) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ t : ℝ, |t| ≤ ε ∧
      dot (fun i => s*(y i + t*z i)) (fun i => s*(y i + t*z i)) ≤ 1 ∧
      gap x (fun i => s*(y i + t*z i)) ≤ gap x y - ε^2 := by
  obtain ⟨t,ht,ht'⟩ : ∃ t : ℝ, |t| = ε ∧ ε^2 ≤ t * (dot x z - dot y z) := by
    rcases le_total 0 (dot x z - dot y z) with ha|ha
    · rw [abs_of_nonneg ha] at he
      exact ⟨ε,abs_of_pos hp,by rw [sq];exact mul_le_mul_of_nonneg_left he.le hp.le⟩
    rw [abs_of_nonpos ha] at he
    refine ⟨-ε,by rw [abs_neg,abs_of_pos hp],?_⟩
    linarith only [mul_le_mul_of_nonneg_left he.le hp.le]
  obtain ⟨s,hs,ha,hb⟩ := clip hx (fun i => y i + t*z i)
  refine ⟨s,hs,t,ht.le,ha,hb.trans ?_⟩
  rw [gap_step]
  have hc : t^2 = ε^2 := by rw [←ht,sq_abs]
  rw [hc]
  linarith only [ht',mul_le_of_le_one_right (sq_nonneg ε) hz]

def combo (X : U → I → ℝ) (v : Fin m → U) (a : Fin m → ℝ) :=
  fun i => ∑ j, a j * X (v j) i

omit [Fintype I] in
lemma combo_extend (X : U → I → ℝ) (v : Fin m → U) (a : Fin m → ℝ)
    (u : U) (s t : ℝ) :
    combo X (Fin.cons u v) (Fin.cons (s*t) (fun i => s*a i)) =
    fun i => s*(combo X v a i + t*X u i) := by
  funext i
  simp only [combo,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_add,mul_sum,mul_assoc, add_comm]

end
end Linnik2.Balsam

end

/- BalsamNet -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {x : I → ℝ} {X : U → I → ℝ}

def Close (ε : ℝ) (x : I → ℝ) (X : U → I → ℝ) (y : I → ℝ) :=
  ∀ u, |dot x (X u) - dot y (X u)| ≤ ε

lemma progress [Nonempty U] (hx : dot x x ≤ 1) (hX : ∀ u, dot (X u) (X u) ≤ 1)
    (hp : 0 < ε) (m : ℕ) :
    ∃ (v : Fin m → U) (a : Fin m → ℝ), (∀ j, |a j| ≤ ε) ∧
      dot (combo X v a) (combo X v a) ≤ 1 ∧
      (Close ε x X (combo X v a) ∨ gap x (combo X v a) ≤ 1-(m:ℝ)*ε^2) := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,fun j => Fin.elim0 j,?_,Or.inr ?_⟩
    · simp [dot,combo,Fin.sum_univ_zero]
    simpa [gap,combo,dot_self,Fin.sum_univ_zero] using hx
  | succ m ih =>
    obtain ⟨v,a,ha,hb,hc⟩ := ih
    by_cases h : Close ε x X (combo X v a)
    · obtain ⟨u⟩ : Nonempty U := inferInstance
      refine ⟨Fin.cons u v,Fin.cons (1*0) (fun i => 1*a i),?_,?_,Or.inl ?_⟩
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using hp.le
        simpa using ha i
      · rw [combo_extend]; simpa only [zero_mul,add_zero,one_mul] using hb
      rw [combo_extend]; simpa only [zero_mul,add_zero,one_mul] using h
    replace hc := hc.resolve_left h
    unfold Close at h
    push Not at h
    obtain ⟨u,hu⟩ := h
    obtain ⟨s,hs,t,ht,he,hg⟩ := improve hx (hX u) hu hp
    refine ⟨Fin.cons u v,Fin.cons (s*t) (fun i => s*a i),?_,?_,Or.inr ?_⟩
    · intro j
      have hj {r : ℝ} (hr : |r| ≤ ε) : |s*r| ≤ ε := by
        rw [abs_mul,abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans hr
      exact Fin.cases (by rw [Fin.cons_zero];exact hj ht)
        (fun i => by rw [Fin.cons_succ];exact hj (ha i)) j
    · rw [combo_extend];exact he
    rw [combo_extend,Nat.cast_succ]
    linarith only [hg,hc]

theorem net [Nonempty U] (hx : dot x x ≤ 1) (hX : ∀ u, dot (X u) (X u) ≤ 1)
    (hp : 0 < ε) (hm : 1 < (m:ℝ)*ε^2) :
    ∃ (v : Fin m → U) (a : Fin m → ℝ), (∀ j, |a j| ≤ ε) ∧
      dot (combo X v a) (combo X v a) ≤ 1 ∧ Close ε x X (combo X v a) := by
  obtain ⟨v,a,ha,hb,hc⟩ := progress hx hX hp m
  exact ⟨v,a,ha,hb,hc.resolve_right (fun hh =>
    (sub_neg.mpr hm).not_ge ((expect_nonneg fun _ _ => sq_nonneg _).trans hh))⟩

end
end Linnik2.Balsam

end

/- BalsamCombo -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {X : U → I → ℝ} {Y : U → J → ℝ} {v : Fin m → U} {a : Fin m → ℝ}

lemma dot_combo (X : U → I → ℝ) (v : Fin m → U) (a : Fin m → ℝ) (x : I → ℝ) :
    dot (combo X v a) x = ∑ j, a j * dot (X (v j)) x := by
  simp only [dot,combo,sum_mul,expect_sum_comm,mul_assoc,←mul_expect]

lemma sum_bound {p q : Fin m → ℝ} (ha : ∀ j, |a j| ≤ 1)
    (h : ∀ j, |p j - q j| ≤ δ) :
    |(∑ j, a j * p j) - ∑ j, a j * q j| ≤ (m:ℝ)*δ := by
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  simpa using sum_le_sum (s := univ) (fun j _ =>
    show |a j * p j - a j * q j| ≤ δ by
      rw [←mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha j)).trans (h j))

lemma combo_err (ha : ∀ j, |a j| ≤ 1) {u : U}
    (h : ∀ j, |dot (X (v j)) (X u) - dot (Y (v j)) (Y u)| ≤ δ) :
    |dot (combo X v a) (X u) - dot (combo Y v a) (Y u)| ≤ (m:ℝ)*δ := by
  rw [dot_combo,dot_combo];exact sum_bound ha h

lemma combo_square (ha : ∀ j, |a j| ≤ 1)
    (h : ∀ j l, |dot (X (v j)) (X (v l)) - dot (Y (v j)) (Y (v l))| ≤ δ) :
    |dot (combo X v a) (combo X v a) - dot (combo Y v a) (combo Y v a)| ≤
      (m:ℝ)*((m:ℝ)*δ) := by
  rw [dot_combo,dot_combo]
  apply sum_bound ha
  intro j
  rw [dot_symm,dot_symm (Y _)]
  exact combo_err ha (fun i => h i j)

end
end Linnik2.Balsam

end

/- BalsamTransfer -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {x : I → ℝ} {X : U → I → ℝ} {Y : U → J → ℝ} {v : Fin m → U} {a : Fin m → ℝ}
variable {k : ℕ}

structure Patch (x : I → ℝ) (X : U → I → ℝ) (ε : ℝ) (m : ℕ) where
  v : Fin m → U
  a : Fin m → ℝ
  small : ∀ j, |a j| ≤ 1
  unit : dot (combo X v a) (combo X v a) ≤ 1
  close : Close ε x X (combo X v a)

lemma patch [Nonempty U] (hx : dot x x ≤ 1) (hX : ∀ u, dot (X u) (X u) ≤ 1)
    (hp : 0 < ε) (hε : ε ≤ 1) (hm : 1 < (m:ℝ)*ε^2) :
    Nonempty (Patch x X ε m) := by
  obtain ⟨v,a,ha,hb,hc⟩ := net hx hX hp hm
  exact ⟨⟨v,a,fun j => (ha j).trans hε,hb,hc⟩⟩

variable (P : Patch x X ε m)
def Patch.copy (P : Patch x X ε m) (Y : U → J → ℝ) := combo Y P.v P.a

lemma Patch.size (P : Patch x X ε m)
    (h : ∀ j l, |dot (X (P.v j)) (X (P.v l)) - dot (Y (P.v j)) (Y (P.v l))| ≤ δ)
    (hd : (m:ℝ)*((m:ℝ)*δ) ≤ ε) :
    dot (P.copy Y) (P.copy Y) ≤ 1+ε := by
  have b := (abs_le.mp ((combo_square P.small h).trans hd)).1
  unfold copy
  linarith only [b,P.unit]

lemma Patch.score (P : Patch x X ε m) (u : U)
    (h : ∀ j, |dot (X (P.v j)) (X u) - dot (Y (P.v j)) (Y u)| ≤ δ)
    (hd : (m:ℝ)*δ ≤ ε) :
    |dot x (X u) - dot (P.copy Y) (Y u)| ≤ 2*ε := by
  rw [two_mul]
  exact (abs_sub_le _ (dot (combo X P.v P.a) (X u)) _).trans
    (add_le_add (P.close u) ((combo_err P.small h).trans hd))

lemma power_dist {p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) (h : |p-q| ≤ δ) (k : ℕ) :
    |p^k-q^k| ≤ k*δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : p^(k+1)-q^(k+1) = (p^k-q^k)*p+q^k*(p-q) := by ring
    rw [he,Nat.cast_succ,add_mul,one_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_pow]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hp).trans ih)
      ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hq)).trans h)

end
end Linnik2.Balsam

end

/- BalsamTensor -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ}

def tensor (k : ℕ) (x : I → ℝ) (p : Fin k → I) := ∏ j, x (p j)

lemma avg_power (x : I → ℝ) (k : ℕ) :
    (𝔼 p, tensor k x p) = (𝔼 i, x i)^k := by
  have he : (∑ i, x i)^k = ∏ _ : Fin k, ∑ i, x i := by simp
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,div_pow,he,Fintype.prod_sum]
  simp only [tensor,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

lemma dot_tensor (x y : I → ℝ) (k : ℕ) :
    dot (tensor k x) (tensor k y) = dot x y ^ k := by
  unfold dot
  rw [←avg_power]
  simp only [tensor,prod_mul_distrib]

def block (f : I → J → ℝ) : I × J → ℝ := fun p => f p.1 p.2
lemma dot_block (f g : I → J → ℝ) :
    dot (block f) (block g) = 𝔼 i, dot (f i) (g i) := by
  unfold dot
  rw [←univ_product_univ,expect_product]
  rfl

lemma dot_unit {f g : I → ℝ} (hf : ∀ i, (f i)^2 ≤ 1) (hg : ∀ i, (g i)^2 ≤ 1) :
    |dot f g| ≤ 1 := by
  rcases isEmpty_or_nonempty I with h|h
  · simp [dot,expect_eq_sum_div_card]
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,sq (1:ℝ)]
  exact (expect_mul_sq_le_sq_mul_sq univ f g).trans (mul_le_mul
    (expect_le univ_nonempty fun i _ => hf i)
    (expect_le univ_nonempty fun i _ => hg i)
    (expect_nonneg fun _ _ => sq_nonneg _) zero_le_one)

end
end Linnik2.Balsam

end

/- BalsamFrame -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry

structure Frame (U : Type) (k d : ℕ) where
  I : Type
  [fin : Fintype I]
  x : I → ℝ
  X : U → I → ℝ
  f : U → Fin d → Bool → ℝ
  hx : dot x x ≤ 1
  hf : ∀ u i j, f u i j ^ 2 ≤ 1
  shape : ∀ u v, dot (X u) (X v) = dot (block (f u)) (block (f v)) ^ k

instance frameFintype {V : Type} {i j : ℕ} (F : Frame V i j) : Fintype F.I := F.fin

namespace Frame
variable (F : Frame U k d)
def value (u : U) := dot F.x (F.X u)
def pair (u v : U) := fun i => dot (F.f u i) (F.f v i)
def Y (z : Fin n → Fin d) (u : U) :=
  tensor k (block fun j => F.f u (z j))

lemma shape' (u v : U) : dot (F.X u) (F.X v) = (𝔼 i, F.pair u v i)^k := by
  rw [F.shape,dot_block];rfl

lemma shapeY (z : Fin n → Fin d) (u v : U) :
    dot (F.Y z u) (F.Y z v) = (𝔼 j, F.pair u v (z j))^k := by
  rw [Y,Y,dot_tensor,dot_block];rfl

lemma block_unit (u v : U) (z : Fin n → Fin d) :
    |(𝔼 j, F.pair u v (z j))| ≤ 1 := by
  unfold pair
  rw [←dot_block]
  exact dot_unit (fun i => F.hf _ _ _) (fun i => F.hf _ _ _)

lemma X_le (u : U) : dot (F.X u) (F.X u) ≤ 1 := by
  rw [F.shape]
  exact pow_le_one₀ (dot_nonneg _)
    (le_abs_self _ |>.trans (dot_unit (fun i => F.hf _ _ _) (fun i => F.hf _ _ _)))

lemma pair_le (u v : U) [NeZero d] : (𝔼 i, F.pair u v i ^ 2) ≤ 1 := by
  apply expect_le univ_nonempty
  intro i _
  simpa only [sq_abs,one_pow,pair] using pow_le_pow_left₀ (abs_nonneg _)
    (dot_unit (F.hf u i) (F.hf v i)) 2

lemma power_err (z : Fin n → Fin d) (u v : U)
    (h : |error (F.pair u v) z| ≤ δ) :
    |dot (F.X u) (F.X v) - dot (F.Y z u) (F.Y z v)| ≤ k*δ := by
  rw [F.shape',F.shapeY,abs_sub_comm]
  exact power_dist (F.block_unit u v z) (F.block_unit u v id) h k

end Frame

end
end Linnik2.Balsam

end

/- BalsamJoint -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry

abbrev Check := {d n : ℕ} → (Fin n → Fin d) → (Fin d → ℝ) → (Fin d → ℝ) → Prop

def Joint (T : Gauge) (C : Check) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : Scan I) (δ : ℝ), 0 < δ ∧ A.mass = T.scan.mass ∧
  ∀ {d n : ℕ} [NeZero n] (z : Fin n → Fin d) {u v : Fin d → ℝ}, valid u → valid v →
    A.record δ u z → A.record δ v z → (∀ i, u (z i)^2+v (z i)^2 ≤ 1+δ^2) → C z u v

variable {T : Gauge} {C D : Check} {z : Fin n → Fin d} {u : Fin d → ℝ}

def join (A : Scan I) (B : Scan J) : Scan (I ⊕ J) where
  mass := A.mass
  nn := A.nn
  sum := A.sum
  read := fun d u => Sum.elim (A.read d u) (B.read d u)
  unit := by
    intro d u hu i
    cases i with
    | inl i => exact A.unit hu i
    | inr i => exact B.unit hu i

lemma loss_join (A : Scan I) (B : Scan J) (u : Fin d → ℝ) (z : Fin n → Fin d) :
    (join A B).loss u z = A.loss u z + B.loss u z := by
  rw [Scan.loss,Fintype.sum_sum_type]
  rfl

lemma lower {A : Scan I} (hp : 0 < δ) (he : δ ≤ ε) (h : A.record δ u z) :
    A.record ε u z :=
  ⟨h.1.trans (pow_le_pow_left₀ hp.le he _),h.2.trans (by linarith only [he])⟩

lemma halves {A : Scan I} {B : Scan J} (he : A.mass = B.mass)
    (h : (join A B).record δ u z) : A.record δ u z ∧ B.record δ u z := by
  have hl := h.1
  rw [loss_join] at hl
  have hr := h.2
  change (𝔼 i, A.mass d (z i)) ≤ 1+δ at hr
  refine ⟨⟨(le_add_of_nonneg_right ?_).trans hl,hr⟩,
    (le_add_of_nonneg_left ?_).trans hl,by rw [←he];exact hr⟩ <;>
    exact sum_nonneg fun _ _ => sq_nonneg _

lemma Joint.and (h : Joint T C) (g : Joint T D) :
    Joint T (fun z u v => C z u v ∧ D z u v) := by
  obtain ⟨I,hI,A,a,ha,ea,hc⟩ := h
  obtain ⟨J,hJ,B,b,hb,eb,hd⟩ := g
  have hp := lt_min ha hb
  have hw := ea.trans eb.symm
  refine ⟨I ⊕ J,inferInstance,join A B,min a b,hp,ea,?_⟩
  intro d n _ z u v hu hv h₁ h₂ ht
  have hj := halves hw h₁
  have hk := halves hw h₂
  have cut (s : ℝ) (hs : min a b ≤ s) (i : Fin n) :=
    (ht i).trans (add_le_add le_rfl (pow_le_pow_left₀ hp.le hs _))
  exact ⟨hc z hu hv (lower hp (min_le_left ..) hj.1) (lower hp (min_le_left ..) hk.1)
      (cut _ (min_le_left ..)),
    hd z hu hv (lower hp (min_le_right ..) hj.2) (lower hp (min_le_right ..) hk.2)
      (cut _ (min_le_right ..))⟩

end
end Linnik2.Balsam

end

/- BalsamSpot -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry

variable {T : Gauge} {C D : Check}

def Simul (C : Check) (u v : Fin d → ℝ) :=
  ∃ (n : ℕ) (_ : NeZero n) (z : Fin n → Fin d), C z u v

def clash (C : Check) : Clash :=
  fun {d n} u v => ∃ h : n = d, ¬Simul C u (h ▸ v)

theorem Joint.extend {ρ : Finch.Pine.Law} {H : Clash} (h : Joint T C)
    (he : Choir ρ H) : Choir ρ (either H (clash C)) := by
  obtain ⟨I,hI,A,a,ha,_,hc⟩ := h
  have hp : 0 < min a 0.1 := lt_min ha (by norm_num)
  have hc' : A.conclusive (min a 0.1) (clash C) := by
    intro d n _ u v z hu hv h₁ h₂ ht h
    exact h.choose_spec ⟨n,inferInstance,z,
      hc z hu hv (lower hp (min_le_left ..) h₁) (lower hp (min_le_left ..) h₂)
        (fun i => (ht i).trans (add_le_add le_rfl
          (pow_le_pow_left₀ hp.le (min_le_left ..) _)))⟩
  intro J _ E F G hh
  exact Choir.extend he hc' hp (min_le_right ..) E hh

lemma Joint.imp (h : Joint T C)
    (ht : ∀ {d n} [NeZero n] {z : Fin n → Fin d} {u v : Fin d → ℝ},
      valid u → valid v → C z u v → D z u v) : Joint T D := by
  obtain ⟨I,hI,A,a,ha,ea,hc⟩ := h
  refine ⟨I,hI,A,a,ha,ea,?_⟩
  intro d n _ z u v hu hv h₁ h₂ h₃
  exact ht hu hv (hc z hu hv h₁ h₂ h₃)

def spot (T : Gauge) (ε : ℝ) : Check := fun z u v =>
  Observe T ε z u ∧ Observe T ε z v ∧ ∀ i, u (z i)^2+v (z i)^2 ≤ 1+ε^2

theorem spot_joint (T : Gauge) (hε : 0 < ε) : Joint T (spot T ε) := by
  refine ⟨Fin 4,inferInstance,T.scan,ε,hε,rfl,?_⟩
  intro d n _ z u v hu hv h₁ h₂ ht
  exact ⟨observe hε hu h₁,observe hε hv h₂,ht⟩

end
end Linnik2.Balsam

end

/- BalsamDeck -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry

abbrev Deck (R : Type) (k d : ℕ) := Frame (R × (Fin d → ℝ)) k d
abbrev Series (R : Type) (k : ℕ) := ∀ d, Deck R k d

def localizes (B : Series R k) (ε : ℝ) : Check := fun z u v =>
  ∃ y, dot y y ≤ 1+ε ∧
    (∀ r, |(B _).value (r,u) - dot y ((B _).Y z (r,u))| ≤ 2*ε) ∧
    (∀ r, |(B _).value (r,v) - dot y ((B _).Y z (r,v))| ≤ 2*ε)

abbrev Crew (B : Series R k) (ε : ℝ) (m : ℕ) :=
  ∀ d, Patch (B d).x (B d).X ε m

lemma crew [Nonempty R] (B : Series R k) (hp : 0 < ε) (he : ε ≤ 1) :
    ∃ m : ℕ, Nonempty (Crew B ε m) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε^2)
  exact ⟨m,⟨fun d => (patch (B d).hx (B d).X_le hp he
    ((div_lt_iff₀ (by positivity)).mp hm)).some⟩⟩

def panel (B : Series R k) (P : Crew B ε m) (T : Gauge) :
    Scan ((Fin m × Fin m) ⊕ (Fin m × R)) where
  mass := T.scan.mass
  nn := T.scan.nn
  sum := T.scan.sum
  read := fun d u => Sum.elim
    (fun p => (B d).pair ((P d).v p.1) ((P d).v p.2))
    (fun p => (B d).pair ((P d).v p.1) (p.2,u))
  unit := by
    intro d u hu j
    have : NeZero d := ⟨hu.1⟩
    cases j <;> exact (B d).pair_le _ _

lemma steps (m k : ℕ) (hp : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    (m:ℝ)*((m:ℝ)*(k*δ)) ≤ ε ∧ (m:ℝ)*(k*δ) ≤ ε := by
  let a := (m:ℝ)*(m*k) + m*k + 1
  have ha : 0 < a := by unfold a; positivity
  let δ := ε/a
  have hd : 0 < δ := by unfold δ; positivity
  have he : a*δ = ε := mul_div_cancel₀ ε ha.ne'
  unfold a at he
  refine ⟨δ,hd,?_,?_⟩
  · linarith only [he,hd,show (0:ℝ) ≤ m*k*δ by positivity]
  linarith only [he,hd,show (0:ℝ) ≤ m*(m*k)*δ by positivity]

end
end Linnik2.Balsam

end

/- BalsamRelay -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry

variable [Fintype R] {B : Series R k} {P : Crew B ε m} {T : Gauge} {z : Fin n → Fin d}
    {u v : Fin d → ℝ}

lemma relay (hδ : 0 < δ) (hu : (panel B P T).record δ u z)
    (hm : (m:ℝ)*(k*δ) ≤ ε) (r : R) :
    |(B d).value (r,u) - dot ((P d).copy ((B d).Y z)) ((B d).Y z (r,u))| ≤ 2*ε :=
  (P d).score _ (fun j => (B d).power_err z _ _
    (hu.error_le hδ (.inr (j,r)))) hm

lemma weight (hδ : 0 < δ) (hu : (panel B P T).record δ u z)
    (hm : (m:ℝ)*((m:ℝ)*(k*δ)) ≤ ε) :
    dot ((P d).copy ((B d).Y z)) ((P d).copy ((B d).Y z)) ≤ 1+ε :=
  (P d).size (fun j l => (B d).power_err z _ _
    (hu.error_le hδ (.inl (j,l)))) hm

theorem local_joint [Nonempty R] (T : Gauge) (B : Series R k)
    (hp : 0 < ε) (he : ε ≤ 1) : Joint T (localizes B ε) := by
  obtain ⟨m,⟨P⟩⟩ := crew B hp he
  obtain ⟨δ,hδ,ha,hb⟩ := steps m k hp
  refine ⟨_,inferInstance,panel B P T,δ,hδ,rfl,?_⟩
  intro d n _ z u v _ _ h₁ h₂ _
  exact ⟨(P d).copy ((B d).Y z),weight hδ h₁ ha,relay hδ h₁ hb,relay hδ h₂ hb⟩

end
end Linnik2.Balsam

end

/- BalsamSigned -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry

variable {T : Gauge} {u v : Fin d → ℝ} {z : Fin n → Fin d}

def cross (z : Fin n → Fin d) (u v : Fin d → ℝ) :=
  𝔼 i, centre u (z i) * centre v (z i)

lemma abs_add_mul {a b x y : ℝ} (hx : |x| ≤ δ) (hy : |y| ≤ δ) :
    |a*x + b*y| ≤ (|a|+|b|)*δ := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

lemma signed (hu : Observe T δ z u) (hv : Observe T δ z v) (hp : 0 < δ) (a b : ℝ) :
    2*a*b*(T.cov u * T.cov v - cross z u v) ≤
      a^2*T.diag δ u + b^2*T.diag δ v := by
  let f := fun j => T.field d (z j)
  let x := fun j => centre u (z j)
  let y := fun j => centre v (z j)
  let h := a*T.cov u + b*T.cov v
  have hh : |h| ≤ |a|+|b| := by
    simpa only [mul_one] using abs_add_mul (a:=a) (b:=b)
      (Gauge.cov_abs (T:=T) hu.validAt) (Gauge.cov_abs (T:=T) hv.validAt)
  have he : |a*(𝔼 i, f i*x i)+b*(𝔼 i, f i*y i)-h| ≤ (|a|+|b|)*δ := by
    unfold h
    rw [add_sub_add_comm,←mul_sub,←mul_sub]
    exact abs_add_mul hu.grad hv.grad
  have hg := (gram f x y a b h).trans (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hu.norm (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hu.second (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left hv.second (sq_nonneg _))) le_rfl)
  have hw : (|a|+|b|)^2 ≤ 2*(a^2+b^2) := by
    linarith only [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]
  have hh' := estimate hp hh he
  change _ ≤ _ + 2*a*b*cross z u v at hg
  unfold h at hg hh'
  unfold Gauge.diag
  linarith only [hg,hh',mul_le_mul_of_nonneg_right hw hp.le,
    mul_nonneg (sq_nonneg a) hp.le,mul_nonneg (sq_nonneg b) hp.le]

end
end Linnik2.Balsam

end

/- BalsamRange -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry

open Linnik2.Blue
variable {T : Gauge} {u v : Fin d → ℝ} {z : Fin n → Fin d}

def tube (T : Gauge) (δ : ℝ) (u v : Fin d → ℝ) :=
  √(T.diag δ u) * √(T.diag δ v)

lemma residue (hu : Observe T δ z u) (hv : Observe T δ z v) (hp : 0 < δ) :
    |cross z u v - T.cov u * T.cov v| ≤ tube T δ u v := by
  apply abs_le.mpr
  have h := T.diag_pos hp hu.validAt
  have g := T.diag_pos hp hv.validAt
  constructor
  · have hm := cone h g (C:=T.cov u*T.cov v - cross z u v)
      (fun a b _ _ => signed hu hv hp a b)
    unfold tube
    linarith only [hm]
  apply cone h g
  intro a b _ _
  linarith only [signed hu hv hp a (-b)]

lemma floor [NeZero n] (hu : Observe T δ z u) (hv : Observe T δ z v) (hp : 0 < δ) :
    -(cross z u v) ≤ (1-plain d u)*(1-plain d v) + 2*δ := by
  let a := plain d u
  let b := plain d v
  have h (j : Fin n) :
      (1-b)*u (z j) + (1-a)*v (z j) - 1 + a*b ≤
        centre u (z j)*centre v (z j) := by
    unfold centre a b
    linarith only [mul_nonneg (sub_nonneg.mpr (hu.validAt.2 (z j)).2)
      (sub_nonneg.mpr (hv.validAt.2 (z j)).2)]
  have ht := expect_le_expect (s:=univ) fun j _ => h j
  simp only [expect_add_distrib,expect_sub_distrib,←mul_expect,expect_const univ_nonempty,a,b] at ht
  obtain ⟨ua,ub⟩ := mean_mem hu.validAt
  obtain ⟨va,vb⟩ := mean_mem hv.validAt
  unfold cross
  linarith only [ht,mul_le_mul_of_nonneg_left hu.avg (sub_nonneg.mpr vb),
    mul_le_mul_of_nonneg_left hv.avg (sub_nonneg.mpr ub),mul_nonneg hp.le ua,mul_nonneg hp.le va]

def ceiling (T : Gauge) (δ : ℝ) (u v : Fin d → ℝ) :=
  min (min (T.rim u) (T.rim v) - plain d u * plain d v + 4*δ)
    (T.cov u*T.cov v + tube T δ u v)

def depth (T : Gauge) (δ : ℝ) (u v : Fin d → ℝ) :=
  min ((1-plain d u)*(1-plain d v) + 2*δ)
    (tube T δ u v - T.cov u*T.cov v)

theorem range [NeZero n] (h : spot T δ z u v) (hp : 0 < δ) :
    -depth T δ u v ≤ cross z u v ∧ cross z u v ≤ ceiling T δ u v := by
  obtain ⟨hu,hv,ht⟩ := h
  obtain ⟨hl,hr⟩ := abs_le.mp (residue hu hv hp)
  have h₁ := hu.cross hv hp ht
  have h₂ := hv.cross hu hp (fun j => by rw [add_comm]; exact ht j)
  simp_rw [mul_comm (centre v _)] at h₂
  unfold depth ceiling cross at *
  refine ⟨neg_le.mp ?_, le_min ?_ (by linarith only [hr])⟩
  · exact le_min (floor hu hv hp) (by linarith only [hl])
  rcases min_choice (T.rim u) (T.rim v) with h|h <;>
    rw [h] <;> linarith only [h₁,h₂]

end
end Linnik2.Balsam

end

/- BalsamCost -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry
open Linnik2.Blue

variable {T : Gauge} {u v : Fin d → ℝ} {z : Fin n → Fin d}
    {B : Series R k} {a b : ℝ}

lemma inner_limit {x y w : I → ℝ} {A B : ℝ} (hp : 0 < ε)
    (hw : dot w w ≤ 1+ε) (hx : A ≤ dot w x) (hy : B ≤ dot w y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max 0 (a*A+b*B)^2 ≤ (1+ε)*(a^2*dot x x + b^2*dot y y + 2*a*b*dot x y) := by
  have hf (h : ℝ) (hh : 0 ≤ h) :
      2*h*(a*A+b*B) ≤ h^2*(1+ε)+(a^2*dot x x+b^2*dot y y+2*a*b*dot x y) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)) (show 0 ≤ 2*h by positivity)).trans ?_
    simp only [←add_assoc,dot_self]
    rw [dot_self] at hw
    exact (gram w x y a b h).trans (add_le_add (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) le_rfl) le_rfl) le_rfl)
  rcases le_total (a*A+b*B) 0 with hu|hu
  · rw [max_eq_left hu]
    have : 0 ≤ a^2*dot x x+b^2*dot y y+2*a*b*dot x y := by simpa using hf 0 le_rfl
    rw [sq,zero_mul]
    positivity
  rw [max_eq_right hu]
  have hh := hf ((a*A+b*B)/(1+ε)) (by positivity)
  field_simp at hh
  linarith only [hh]

def sample (F : Deck R k d) (z : Fin n → Fin d)
    (r s : R) (u v : Fin d → ℝ) := 𝔼 i, F.pair (r,u) (s,v) (z i)

lemma local_bound (h : localizes B ε z u v) (hp : 0 < ε) (r s : R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max 0 (a*((B d).value (r,u)-2*ε)+b*((B d).value (s,v)-2*ε))^2 ≤
      (1+ε)*(a^2*(sample (B d) z r r u u)^k + b^2*(sample (B d) z s s v v)^k +
      2*a*b*(sample (B d) z r s u v)^k) := by
  obtain ⟨w,hw,h₁,h₂⟩ := h
  unfold sample
  rw [←Frame.shapeY,←Frame.shapeY,←Frame.shapeY]
  apply inner_limit hp hw _ _ ha hb
  · linarith only [(abs_le.mp (h₁ r)).2]
  linarith only [(abs_le.mp (h₂ s)).2]

end
end Linnik2.Balsam

end

/- BalsamPlane -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry
open Linnik2.Blue

lemma dot_bool (f g : Bool → ℝ) :
    dot f g = (f true*g true + f false*g false)/2 := by
  rw [dot,Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  norm_num

structure Plane (k d : ℕ) where
  deck : Deck Unit k d
  left : ∀ {u : Fin d → ℝ}, valid u → ∀ i, deck.f ((),u) i true = centre u i

abbrev Book (k : ℕ) := ∀ d, Plane k d

namespace Plane
variable (F : Plane k d) (u v : Fin d → ℝ) (z : Fin n → Fin d)
def base := F.deck.value ((),u)
def side := fun i => F.deck.f ((),u) i false
def extra := 𝔼 i, F.side u i ^ 2
def scale := squared d u - plain d u ^ 2 + F.extra u
def rest := 𝔼 j, F.side u (z j) * F.side v (z j)

lemma diag [NeZero d] : 0 ≤ F.scale u := by
  unfold scale extra
  rw [←centre_eq]
  exact add_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)

lemma avg {u v : Fin d → ℝ} (hu : valid u) (hv : valid v) :
    sample F.deck z () () u v = (cross z u v + F.rest u v z)/2 := by
  unfold sample cross rest side
  simp only [Frame.pair,dot_bool,F.left hu,F.left hv,expect_add_distrib,←expect_div]

def stable (δ : ℝ) := (𝔼 j, F.side u (z j)^2) ≤ F.extra u + δ

lemma measured {u : Fin d → ℝ} {z : Fin n → Fin d} {T : Gauge}
    (hu : Observe T δ z u) (hh : F.stable u z δ) :
    sample F.deck z () () u u ≤ (F.scale u + 2*δ)/2 := by
  rw [F.avg z hu.validAt hu.validAt]
  unfold scale cross rest
  simp only [←sq]
  unfold stable at hh
  linarith only [hu.second,hh]

lemma margin {u v : Fin d → ℝ} {z : Fin n → Fin d} (hδ : 0 < δ)
    (hu : F.stable u z δ) (hv : F.stable v z δ) :
    |F.rest u v z| ≤ √(F.extra u + δ) * √(F.extra v + δ) := by
  have hm (u : Fin d → ℝ) : 0 ≤ F.extra u := expect_nonneg fun _ _ => sq_nonneg _
  have h₁ := add_nonneg (hm u) hδ.le
  have h₂ := add_nonneg (hm v) hδ.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt h₁,sq_sqrt h₂]
  exact (expect_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul hu hv
    (expect_nonneg fun _ _ => sq_nonneg _) h₁)

end Plane

end
end Linnik2.Balsam

end

/- BalsamRead -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry
open Linnik2.Blue

variable (B : Book k) (T : Gauge)

def extraScan : Scan Unit where
  mass := T.scan.mass
  nn := T.scan.nn
  sum := T.scan.sum
  read := fun d u _ i => (B d).side u i ^2
  unit := by
    intro d u hu _
    have : NeZero d := ⟨hu.1⟩
    exact expect_le univ_nonempty fun i _ => pow_le_one₀ (sq_nonneg _)
      ((B d).deck.hf ((),u) i false)

def steady (B : Book k) (ε : ℝ) : Check := fun z u v =>
  (B _).stable u z ε ∧ (B _).stable v z ε

theorem steady_joint (hp : 0 < ε) : Joint T (steady B ε) := by
  have aux {d n : ℕ} {z : Fin n → Fin d} {u : Fin d → ℝ}
      (h : (extraScan B T).record ε u z) : (B d).stable u z ε := by
    have ht : (𝔼 i, (B d).side u (z i) ^ 2) - (B d).extra u ≤ ε :=
      (abs_le.mp (h.error_le hp ())).2
    exact sub_le_iff_le_add'.mp ht
  refine ⟨Unit,inferInstance,extraScan B T,ε,hp,rfl,?_⟩
  intro d n _ z u v _ _ h₁ h₂ _
  exact ⟨aux h₁,aux h₂⟩

def audit (B : Book k) (ε : ℝ) : Check := fun z u v =>
  steady B ε z u v ∧ localizes (fun d => (B d).deck) ε z u v

theorem audit_joint (hp : 0 < ε) (he : ε ≤ 1) : Joint T (audit B ε) :=
  (steady_joint B T hp).and (local_joint T (fun d => (B d).deck) hp he)

namespace Plane
variable (F : Plane k d) (ε : ℝ) (u v : Fin d → ℝ)

def diagFee := ((F.scale u + 2*ε)/2)^k
def capacity := √(F.extra u + ε) * √(F.extra v + ε)

def Price (x : ℝ) := ∃ r : ℝ, |r| ≤ F.capacity ε u v ∧
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    max 0 (a*(F.base u-2*ε)+b*(F.base v-2*ε))^2 ≤
    (1+ε)*(a^2*F.diagFee ε u+b^2*F.diagFee ε v+2*a*b*((x+r)/2)^k)

lemma measure_power {T : Gauge} {u : Fin d → ℝ} {z : Fin n → Fin d}
    (hu : Observe T ε z u) (hh : F.stable u z ε) :
    sample F.deck z () () u u ^ k ≤ F.diagFee ε u :=
  pow_le_pow_left₀ (expect_nonneg fun _ _ => dot_nonneg _) (F.measured hu hh) _

end Plane

end
end Linnik2.Balsam

end

/- LupinWatch -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry
open Linnik2.Blue

variable {d n : ℕ} {b : (ZMod 35)ˣ} {T : Gauge}
variable {u v : Fin d → ℝ} {z : Fin n → Fin d}

def fine : ℝ := 0.0000000000000001
lemma fine_pos : 0 < fine := by norm_num [fine]

def phase (b : (ZMod 35)ˣ) (i : Fin d) :=
  Mint.score (Caper.clockKey b.val) (Cinnamon.time 12 i)

lemma phase_sq (b : (ZMod 35)ˣ) (i : Fin d) : (phase b i)^2 ≤ 1 := by
  obtain ⟨h₃,h₅,h₇⟩ := Caper.valid35 b
  obtain ⟨c,r,h⟩ := Mint.score_exists h₃ h₅ h₇
  rw [phase,h]
  obtain ⟨ha,hb⟩ := Mint.ranged c (Cinnamon.time 12 i-r)
  nlinarith only [ha,hb]

abbrev Label := (ZMod 35)ˣ × Fin 7 × Fin 5 × Bool

def listen (T : Gauge) (d : ℕ) (u : Fin d → ℝ) (l : Label) (i : Fin d) :=
  (if l.2.2.2 then T.field d i else 1) * ((phase l.1 i)^l.2.2.1.val * u i^l.2.1.val)

def watch (T : Gauge) : Scan Label where
  mass := T.scan.mass
  nn := T.scan.nn
  sum := T.scan.sum
  read := listen T
  unit := by
    intro d u hu l
    have : NeZero d := ⟨hu.1⟩
    have hh (i : Fin d) : listen T d u l i ^ 2 ≤
        (if l.2.2.2 then T.field d i else 1)^2 := by
      rw [listen,mul_pow]
      apply mul_le_of_le_one_right (sq_nonneg _)
      rw [mul_pow,←pow_mul,←pow_mul,mul_comm l.2.2.1.val,mul_comm l.2.1.val,pow_mul,pow_mul]
      apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (sq_nonneg _)
        (pow_le_one₀ (hu.2 i).1 (hu.2 i).2))).trans
      exact pow_le_one₀ (sq_nonneg _) (phase_sq _ _)
    apply (expect_le_expect (s:=univ) (fun i _ => hh i)).trans
    cases e : l.2.2.2
    · simp [expect_const univ_nonempty]
    simpa using T.unit d

def gather (T : Gauge) : Check := fun z u v =>
  (watch T).record fine u z ∧ (watch T).record fine v z ∧
    ∀ i, u (z i)^2+v (z i)^2 ≤ 1+fine^2

def AtSample (T : Gauge) (u v : Fin d → ℝ) (x : ℝ) :=
  ∃ (n : ℕ) (_ : NeZero n) (z : Fin n → Fin d), x = cross z u v ∧ gather T z u v

theorem gather_joint (T : Gauge) : Joint T (gather T) := by
  refine ⟨Label,inferInstance,watch T,fine,fine_pos,rfl,?_⟩
  intro _ _ _ _ _ _ _ _ h₁ h₂ ht
  exact ⟨h₁,h₂,ht⟩

end
end Linnik2.Balsam

end

/- BalsamBill -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry
open Linnik2.Blue

variable {B : Book k} {u v : Fin d → ℝ} {z : Fin n → Fin d} {T : Gauge}

lemma charge (h : spot T ε z u v) (hh : audit B ε z u v) (hp : 0 < ε) :
    (B d).Price ε u v (cross z u v) := by
  obtain ⟨hu,hv,_⟩ := h
  obtain ⟨⟨h₁,h₂⟩,hl⟩ := hh
  refine ⟨(B d).rest u v z,(B d).margin hp h₁ h₂,?_⟩
  intro a b ha hb
  refine (local_bound hl hp () () ha hb).trans ?_
  rw [(B d).avg z hu.validAt hv.validAt]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((B d).measure_power ε hu h₁) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ((B d).measure_power ε hv h₂) (sq_nonneg _)))
    le_rfl) (by positivity)

def Session (T : Gauge) (A B : Plane 2 d) (C D : Plane 3 d)
    (ε : ℝ) (u v : Fin d → ℝ) :=
  ∃ x : ℝ, (-depth T ε u v ≤ x ∧ x ≤ ceiling T ε u v) ∧
    AtSample T u v x ∧ A.Price ε u v x ∧ B.Price ε u v x ∧ C.Price ε u v x ∧ D.Price ε u v x

def concert (T : Gauge) (A B : Book 2) (C D : Book 3) (ε : ℝ) : Check :=
  fun {d _} _ u v => Session T (A d) (B d) (C d) (D d) ε u v

theorem concert_joint (T : Gauge) (A B : Book 2) (C D : Book 3) (hp : 0 < ε) (he : ε ≤ 1) :
    Joint T (concert T A B C D ε) := by
  apply ((gather_joint T).and ((spot_joint T hp).and ((audit_joint A T hp he).and ((audit_joint B T hp he).and
    ((audit_joint C T hp he).and (audit_joint D T hp he)))))).imp
  intro d n _ z u v _ _ h
  obtain ⟨hg,h₀,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨cross z u v,range h₀ hp,⟨n,inferInstance,z,rfl,hg⟩,charge h₀ h₁ hp,charge h₀ h₂ hp,charge h₀ h₃ hp,charge h₀ h₄ hp⟩

end
end Linnik2.Balsam

end

/- BalsamLaw -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry
open Linnik2.Blue

def safe (u : Fin d → ℝ) := if valid u then centre u else fun _ => (0:ℝ)

def empty (k d : ℕ) : Plane k d where
  deck := {
    I := Fin k → Fin d × Bool
    x := fun _ => 0
    X := fun r => tensor k (block fun i _ => safe r.2 i)
    f := fun r i _ => safe r.2 i
    hx := by simp [dot]
    hf := by
      intro u i j
      unfold safe
      split
      · exact centre_le ‹_› i
      norm_num
    shape := fun _ _ => dot_tensor _ _ _
  }
  left := by
    intro u hu i
    exact congrFun (ite_eq_left hu) i

variable (ρ σ : Finch.Pine.Law) (a : Input) (w : ℕ → ℝ) (T : Gauge)
    (A B : Book 2) (C D : Book 3)

def tests : Clash := either (menuTests σ a w T 0.00000009)
  (clash (concert T A B C D 0.0000000001))

theorem agreed : Choir ρ (tests σ a w T A B C D) :=
  (concert_joint T A B C D (by norm_num : 0 < (0.0000000001:ℝ)) (by norm_num)).extend
    (Choir.trials ρ σ a w T (by norm_num) (by norm_num))

end
end Linnik2.Balsam

end

/- BalsamBillet -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace BalsamPlan
open Linnik2.Balsam
open Mulberry
variable {a b h : ℝ}
open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

open Mulberry (Gauge)

-- Choices for a single row and length. Only the data at this length enter.
structure Billet (d : ℕ) where
  rho : Law
  tax : Law
  sigma : Law
  field : Input
  width : ℕ → ℝ
  gauge : Gauge
  second : Plane 2 d
  smooth : Plane 2 d
  raw : Plane 3 d
  filtered : Plane 3 d
  amount : ℝ
  slope : ℝ
  flat : ℝ
  net : (Fin d → ℝ) → ℝ
  pos : 0 ≤ amount
  rate : 0 ≤ slope
  floor : 0 ≤ flat
  cap : ∀ u, fair u → net u ≤ 1
  pair : ∀ u v, fair u → fair v → selected rho d u < net u → 0 < net v →
    selected rho d v < net u * selected rho d v + (1-selected rho d u) * net v →
    Session gauge second smooth raw filtered 0.0000000001 u v → menuTests sigma field width gauge 0.00000009 u v

namespace Billet
variable (T : Billet d)

def quote := T.amount * 2.2043 + T.slope * 1.27101 + T.flat * 4.09754

def score (u : Fin d → ℝ) :=
  T.amount * T.net u + T.slope * trimmed T.tax d u + T.flat

def Works (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (K c : ℝ) :=
  T.quote ≤ c ∧ ∀ u, fair u → Fits h b K u (T.score u)

def constant (d : ℕ) (x : ℝ) (hx : 0 ≤ x) : Billet d where
  rho := uniform
  tax := uniform
  sigma := uniform
  field := fun _ _ => 0
  width := fun _ => 0
  gauge := ⟨fun _ _ => 0,by intros; simp⟩
  second := Balsam.empty 2 d
  smooth := Balsam.empty 2 d
  raw := Balsam.empty 3 d
  filtered := Balsam.empty 3 d
  amount := 0
  slope := 0
  flat := x
  net := fun _ => 0
  pos := le_rfl
  rate := le_rfl
  floor := hx
  cap := fun _ _ => zero_le_one
  pair := fun _ _ _ _ _ ht => False.elim (lt_irrefl _ ht)

instance : Inhabited (Billet d) := ⟨constant d 0 le_rfl⟩

end Billet

end BalsamPlan

end
end Linnik2.Finch.Gannet.Canopy

end

/- BalsamThree -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace BalsamPlan
open Linnik2.Balsam
open Mulberry
variable {a b h : ℝ}
open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

open Mulberry (Gauge)

namespace Billet
variable (T : ∀ d, Billet d)

def highLaw := chain (fun d => (T d).rho)
def taxLaw := chain (fun d => (T d).tax)
def screenLaw := chain (fun d => (T d).sigma)
def scanner : Gauge :=
  ⟨fun d => (T d).gauge.field d,fun d _ => (T d).gauge.unit d⟩
def ban : Clash := tests (screenLaw T) (fun d => (T d).field d) (fun d => (T d).width d)
  (scanner T) (fun d => (T d).second) (fun d => (T d).smooth) (fun d => (T d).raw) (fun d => (T d).filtered)
def activeNet : Program := fun d u => if fair u then (T d).net u else 0

theorem approved : Choir (highLaw T) (ban T) :=
  agreed _ _ _ _ _ _ _ _ _

theorem shared : Shareable (highLaw T) 1 (activeNet T) (ban T) := by
  refine ⟨zero_lt_one,?_⟩
  intro d u v hu _ h₁ h₂ h₃
  rw [one_mul] at h₁ h₃
  have hf : fair u := by
    by_contra hx
    rw [show activeNet T d u = 0 from ite_eq_right hx] at h₁
    exact not_lt.mpr (hu.select _).1 h₁
  have hg : fair v := by
    by_contra hx
    rw [show activeNet T d v = 0 from ite_eq_right hx] at h₂
    exact lt_irrefl _ h₂
  simp only [activeNet,ite_eq_left hf,ite_eq_left hg] at h₁ h₂ h₃
  by_cases hj : Session (T d).gauge (T d).second (T d).smooth (T d).raw (T d).filtered
      0.0000000001 u v
  · exact Or.inl ((T d).pair _ _ hf hg h₁ h₂ h₃ hj)
  exact Or.inr ⟨rfl,fun h => hj h.choose_spec.choose_spec.choose_spec⟩

def firstTool := Choir.tool (approved T) (shared T)

lemma firstTool_le {u : Fin d → ℝ} (hu : fair u) :
    (T d).net u ≤ (firstTool T).tag.test d u := by
  have he : activeNet T d u = (T d).net u := ite_eq_left hu
  have hh := Choir.covers (approved T) (shared T) u hu.1 (he.trans_le ((T d).cap u hu))
  rw [one_mul,he] at hh
  exact hh

def tools : Fin 3 → Tool := ![firstTool T,taxTool (taxLaw T),lump]

def collection := univ.image (fun i => (tools T i).tag)

end Billet

end BalsamPlan

end
end Linnik2.Finch.Gannet.Canopy

end

/- BalsamPlan -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace BalsamPlan
open Linnik2.Balsam
open Mulberry
variable {a b h : ℝ}
open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

open Mulberry (Gauge)

namespace Billet
variable (T : ∀ d, Billet d)

theorem applyAt (hw : (T d).Works h b K c) :
    Mix d h b (collection T) K c := by
  let w : Fin 3 → ℝ := ![(T d).amount,(T d).slope,(T d).flat]
  apply pool (L:=tools T) (fun i => mem_image_of_mem (fun j => (tools T j).tag) (mem_univ i)) w
  · intro i
    fin_cases i
    · exact (T d).pos
    · exact (T d).rate
    exact (T d).floor
  · rw [Fin.sum_univ_three]
    exact hw.1
  intro u hu
  apply Fits.more (hw.2 u hu)
  rw [Fin.sum_univ_three]
  change (T d).score u ≤ (T d).amount * (firstTool T).tag.test d u +
      (T d).slope * trimmed (T d).tax d u + (T d).flat * 1
  rw [mul_one]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (firstTool_le T hu)
    (T d).pos) le_rfl) le_rfl

end Billet

def BilletPlan (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (M : Accounts) (K : ℝ), 1 ≤ K ∧
    ∀ᶠ q in atTop, (𝔼 b, M.price q b) ≤ A * (𝔼 b, Briar.mass q.factorial (M.co q) b) + ε ∧
      ∀ b, ∃ T : Billet q.factorial, T.Works (M.co q) b K (M.price q b)

theorem BilletPlan.mixed (h : BilletPlan A) : MixedPlan A := by
  intro ε hε
  obtain ⟨M,K,hK,hp⟩ := h ε hε
  refine ⟨M,K,hK,hp.mono (fun _ h => h.1),?_⟩
  intro x
  let G (q d : ℕ) (T : Billet d) := T.Works (M.co q) (x q) K (M.price q (x q))
  let T (d : ℕ) := Classical.epsilon (G (indexAt d) d)
  refine ⟨Billet.collection T,?_⟩
  filter_upwards [hp,eventually_gt_atTop 1] with q hq hq'
  apply Billet.applyAt T
  change G q _ (Classical.epsilon (G (indexAt q.factorial) _))
  rw [indexAt_fact hq']
  exact Classical.epsilon_spec (hq.2 (x q))

theorem BilletPlan.frozen (h : BilletPlan A) (ha : 0 ≤ A) (hA : A < 7/8) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) := by
  obtain ⟨t,ht,he⟩ : ∃ t : ℝ, 0 < t ∧ A+t*4.09754 < 7/8 := ⟨(7/8-A)/5,by linarith,by linarith⟩
  exact (h.mixed.rates ht).frozen (by positivity) he

end BalsamPlan

end
end Linnik2.Finch.Gannet.Canopy

end

/- BalsamMove -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry
open Linnik2.Blue

def prod (f : I → ℝ) (g : J → ℝ) := fun p : I × J => f p.1*g p.2

lemma dot_prod (f h : I → ℝ) (g l : J → ℝ) :
    dot (prod f g) (prod h l) = dot f h * dot g l := by
  rw [dot,←univ_product_univ,expect_product,dot,dot,expect_mul]
  apply expect_congr rfl
  intro i _
  rw [mul_expect]
  exact expect_congr rfl fun _ _ => by simp only [prod];ring

def Move (f : U → I → ℝ) (X : U → J → ℝ) (c : ℝ) :=
  ∀ x : I → ℝ, ∃ y : J → ℝ, dot y y ≤ dot x x ∧ ∀ u, c*dot y (X u) = dot x (f u)

variable {f : U → I → ℝ} {X : U → J → ℝ}
    {V W : Type} [Fintype V] [Fintype W]
    {g : U → V → ℝ} {Y : U → W → ℝ}

lemma right_dot (x : I × V → ℝ) (f : I → ℝ) (g : V → ℝ) :
    dot x (prod f g) = 𝔼 i, f i * dot (fun j => x (i,j)) g := by
  rw [dot,←univ_product_univ,expect_product]
  apply expect_congr rfl
  intro i _
  rw [dot,mul_expect]
  exact expect_congr rfl fun _ _ => by simp only [prod];ring

lemma left_dot (x : I × V → ℝ) (f : I → ℝ) (g : V → ℝ) :
    dot x (prod f g) = 𝔼 j, g j * dot (fun i => x (i,j)) f := by
  rw [dot,←univ_product_univ,expect_product,expect_comm]
  apply expect_congr rfl
  intro j _
  rw [dot,mul_expect]
  exact expect_congr rfl fun _ _ => by simp only [prod];ring

lemma Move.pair (hf : Move f X s) (hg : Move g Y t) :
    Move (fun u => prod (f u) (g u)) (fun u => prod (X u) (Y u)) (s*t) := by
  intro x
  choose y hy ey using fun i => hg (fun j => x (i,j))
  choose z hz ez using fun j => hf (fun i => y i j)
  refine ⟨fun p => z p.2 p.1,?_,?_⟩
  · rw [dot,dot,←univ_product_univ,←univ_product_univ,expect_product,expect_product,expect_comm]
    refine (expect_le_expect fun j _ => hz j).trans ?_
    unfold dot
    rw [expect_comm]
    exact expect_le_expect fun i _ => hy i
  intro u
  rw [left_dot,mul_comm s t,mul_assoc,mul_expect]
  have h (j : W) : s*(Y u j*dot (z j) (X u)) = Y u j*dot (fun i => y i j) (f u) := by
    rw [mul_left_comm,ez]
  change t*(𝔼 j, s*(Y u j*dot (z j) (X u))) = _
  simp_rw [h]
  change t*(𝔼 j, Y u j*dot (fun i => block y (i,j)) (f u)) = _
  rw [←left_dot (block y),right_dot,right_dot,mul_expect]
  apply expect_congr rfl
  intro i _
  rw [mul_left_comm,←ey]; rfl

end
end Linnik2.Balsam

end

/- BilobaField -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}

structure Kernel (I J : Type) where
  l : I → J → ℝ
  r : I → J → ℝ

variable (K : Kernel I J)

def Kernel.mass (i : I) := (𝔼 j, K.l i j ^ 2) + (𝔼 j, K.r i j ^ 2)

def Kernel.score (x y : I → ℝ) (f : J → ℝ) (i : I) :=
  x i * (𝔼 j, K.l i j * f j) + y i * (𝔼 j, K.r i j * f j)

omit [Fintype I] in
lemma Kernel.nn (i : I) : 0 ≤ K.mass i := add_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)

lemma term_le {x : ℝ} {f : J → ℝ} (w : J → ℝ) (hx : x^2 ≤ 1)
    (hf : (𝔼 j, f j^2) ≤ 4) :
    (x*(𝔼 j, w j*f j))^2 ≤ (𝔼 j, w j^2)*4 := by
  rw [mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) hx).trans
    ((expect_mul_sq_le_sq_mul_sq univ w f).trans
      (mul_le_mul_of_nonneg_left hf (expect_nonneg fun _ _ => sq_nonneg _)))

omit [Fintype I] in
lemma Kernel.score_unit {x y : I → ℝ} {f : J → ℝ} (i : I)
    (hx : x i ^ 2 ≤ 1) (hy : y i ^ 2 ≤ 1) (hf : (𝔼 j, f j ^ 2) ≤ 4) :
    (K.score x y f i/4)^2 ≤ K.mass i := by
  unfold score mass
  have ht (a b : ℝ) : ((a+b)/4)^2 ≤ (a^2+b^2)/8 := by
    linarith only [sq_nonneg (a-b)]
  refine (ht ..).trans ?_
  linarith only [term_le (K.l i) hx hf,term_le (K.r i) hy hf,
    show 0 ≤ (𝔼 j, K.l i j ^ 2) + (𝔼 j, K.r i j ^ 2) from K.nn i]

lemma part_pair (w f g : J → ℝ) (x y a b h : ℝ) :
    2*h*(a*(x*(𝔼 j, w j*f j)) + b*(y*(𝔼 j, w j*g j))) ≤
      h^2*(𝔼 j, w j^2) + a^2*x^2*(𝔼 j, f j^2) + b^2*y^2*(𝔼 j, g j^2) +
      2*a*b*(x*y)*(𝔼 j, f j*g j) := by
  simp only [mul_expect,←expect_add_distrib]
  apply expect_le_expect
  intro j _
  linarith only [sq_nonneg (a*x*f j+b*y*g j-h*w j)]

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaMixed -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}

variable (K : Kernel I J)

omit [Fintype I] in
lemma Kernel.point (x y X Y : I → ℝ) (f g : J → ℝ) (i : I) (a b h : ℝ) :
    2*h*(a*K.score x y f i + b*K.score X Y g i) ≤
      h^2*K.mass i + a^2*(x i^2 + y i^2)*(𝔼 j, f j^2) +
      b^2*(X i^2 + Y i^2)*(𝔼 j, g j^2) +
      2*a*b*(x i*X i + y i*Y i)*(𝔼 j, f j*g j) := by
  unfold score mass
  linarith only [part_pair (K.l i) f g (x i) (X i) a b h,
    part_pair (K.r i) f g (y i) (Y i) a b h]

omit [Fintype I] in
lemma Kernel.project (x y X Y : I → ℝ) (f g : J → ℝ)
    (z : Fin m → I) (a b h : ℝ) :
    2*h*(a*(𝔼 i, K.score x y f (z i)) + b*(𝔼 i, K.score X Y g (z i))) ≤
      h^2*(𝔼 i, K.mass (z i)) +
      a^2*(𝔼 i, (x (z i)^2 + y (z i)^2))*(𝔼 j, f j^2) +
      b^2*(𝔼 i, (X (z i)^2 + Y (z i)^2))*(𝔼 j, g j^2) +
      2*a*b*(𝔼 i, (x (z i)*X (z i) + y (z i)*Y (z i)))*(𝔼 j, f j*g j) := by
  have ht := expect_le_expect (s:=univ) fun i _ => K.point x y X Y f g (z i) a b h
  simpa only [expect_add_distrib,←mul_expect,←expect_mul] using ht

def square (f : I → ℝ) (i : I × I) := f i.1 * f i.2

lemma square_norm (f : I → ℝ) :
    (𝔼 j, square f j ^ 2) = (𝔼 i, f i ^ 2) ^ 2 := by
  rw [sq (𝔼 i, _)]
  exact Tamarack.norm_pair f f

lemma square_pair (f g : I → ℝ) :
    (𝔼 j, square f j * square g j) = (𝔼 i, f i*g i) ^ 2 := by
  rw [←univ_product_univ,expect_product,sq]
  simp only [mul_expect]
  exact expect_congr rfl fun i _ => by
    simp only [expect_mul]
    exact expect_congr rfl fun j _ => by unfold square;ring

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaSheet -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}

structure Sheet (d : ℕ) where
  K : Kernel (Fin d) (Fin d × Fin d)
  side : (Fin d → ℝ) → Fin d → ℝ
  wave : (Fin d → ℝ) → Fin d → ℝ
  mass_le : (𝔼 i, K.mass i) ≤ 1
  side_le : ∀ {u}, valid u → ∀ i, side u i ^ 2 ≤ 1
  wave_le : ∀ {u}, valid u → (𝔼 i, wave u i ^ 2) ≤
    squared d u - plain d u^2 + (𝔼 i, side u i^2)

variable (S : Sheet d) (u : Fin d → ℝ)

def Sheet.mixed := 𝔼 i, S.side u i ^ 2
def Sheet.sigma := squared d u - plain d u ^ 2 + S.mixed u
def Sheet.slice := S.K.score (centre u) (S.side u) (square (S.wave u))
def Sheet.value := 𝔼 i, S.slice u i

lemma Sheet.norm_le {u : Fin d → ℝ} (hu : valid u) :
    (𝔼 j, square (S.wave u) j^2) ≤ S.sigma u ^ 2 := by
  rw [square_norm]
  exact pow_le_pow_left₀ (expect_nonneg fun _ _ => sq_nonneg _) (S.wave_le hu) _

lemma Sheet.sigma_mem {u : Fin d → ℝ} (hu : valid u) : S.sigma u ∈ Set.Icc (0:ℝ) 2 := by
  have : NeZero d := ⟨hu.1⟩
  refine ⟨(expect_nonneg fun _ _ => sq_nonneg _).trans (S.wave_le hu),?_⟩
  unfold sigma mixed
  rw [←centre_eq,show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (expect_le univ_nonempty fun i _ => centre_le hu i)
    (expect_le univ_nonempty fun i _ => S.side_le hu i)

def Sheet.read : Fin 5 → Fin d → ℝ :=
  ![u,fun i => centre u i ^ 2,fun i => arc (u i), fun i => S.side u i ^ 2,
    fun i => S.slice u i/4]

lemma Sheet.read_unit {u : Fin d → ℝ} (hu : valid u) (j : Fin 5) :
    (𝔼 i, S.read u j i^2) ≤ 1 := by
  have : NeZero d := ⟨hu.1⟩
  fin_cases j
  · exact expect_le univ_nonempty fun i _ => pow_le_one₀ (hu.2 i).1 (hu.2 i).2
  · exact expect_le univ_nonempty fun i _ => pow_le_one₀ (sq_nonneg _) (centre_le hu i)
  · exact expect_le univ_nonempty fun i _ => pow_le_one₀ (arc_mem (hu.2 i)).1 (arc_mem (hu.2 i)).2
  · exact expect_le univ_nonempty fun i _ => pow_le_one₀ (sq_nonneg _) (S.side_le hu i)
  have hh : (𝔼 j, square (S.wave u) j ^ 2) ≤ 4 :=
    (S.norm_le hu).trans ((pow_le_pow_left₀ (S.sigma_mem hu).1 (S.sigma_mem hu).2 2).trans
      (by norm_num))
  refine (expect_le_expect ?_).trans S.mass_le
  exact fun i _ => S.K.score_unit (x:=centre u) (y:=S.side u) i
    (centre_le hu i) (S.side_le hu i) hh

def scan (B : ∀ d, Sheet d) : Scan (Fin 5) where
  mass := fun d => (B d).K.mass
  nn := fun d => (B d).K.nn
  sum := fun d _ => (B d).mass_le
  read := fun d => (B d).read
  unit := fun {d} _ => (B d).read_unit

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaRead -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}

variable {B : ∀ d, Sheet d} {T : Gauge} {u v : Fin d → ℝ}
    {z : Fin m → Fin d} {S : Sheet d}

structure Read (T : Gauge) (S : Sheet d) (δ : ℝ) (z : Fin m → Fin d)
    (u : Fin d → ℝ) : Prop where
  ok : valid u
  weight : (𝔼 j, S.K.mass (z j)) ≤ 1+δ
  avg : plain d u - δ ≤ 𝔼 j, u (z j)
  second : (𝔼 j, centre u (z j)^2) ≤ squared d u - plain d u ^ 2 + δ
  arc_le : (𝔼 j, arc (u (z j))) ≤ T.rim u + δ
  side : (𝔼 j, S.side u (z j)^2) ≤ S.mixed u + δ
  score : S.value u - 4*δ ≤ (𝔼 j, S.slice u (z j))

theorem read (T : Gauge) (hδ : 0 < δ) (hu : valid u)
    (h : (scan B).record δ u z) : Read T (B d) δ z u := by
  have : NeZero d := ⟨hu.1⟩
  refine ⟨hu,h.2,?_,?_,?_,?_,?_⟩
  · have ht : -δ ≤ (𝔼 j, u (z j)) - plain d u := (abs_le.mp (h.error_le hδ 0)).1
    linarith only [ht]
  · have ht : (𝔼 j, centre u (z j)^2) - (𝔼 i, centre u i^2) ≤ δ :=
      (abs_le.mp (h.error_le hδ 1)).2
    rw [centre_eq] at ht
    linarith only [ht]
  · have ht : (𝔼 j, arc (u (z j))) - (𝔼 i, arc (u i)) ≤ δ :=
      (abs_le.mp (h.error_le hδ 2)).2
    have hh : (𝔼 i, arc (u i)) ≤ T.rim u :=
      radius_bound (T.field d) hu.2 (by simpa only [one_pow] using T.unit d)
    linarith only [ht,hh]
  · have ht : (𝔼 j, (B d).side u (z j)^2) - (B d).mixed u ≤ δ :=
      (abs_le.mp (h.error_le hδ 3)).2
    linarith only [ht]
  have ht : -δ ≤ (𝔼 j, (B d).slice u (z j)/4) - (𝔼 i, (B d).slice u i/4) :=
    (abs_le.mp (h.error_le hδ 4)).1
  rw [←expect_div,←expect_div] at ht
  unfold Sheet.value
  linarith only [ht]

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaCross -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}

variable {B : ∀ d, Sheet d} {T : Gauge} {u v : Fin d → ℝ}
    {z : Fin m → Fin d} {S : Sheet d}
lemma Read.cross [NeZero m] (hu : Read T S δ z u) (hv : Read T S δ z v)
    (hδ : 0 < δ) (ht : ∀ j, u (z j)^2 + v (z j)^2 ≤ 1+δ^2) :
    (𝔼 j, centre u (z j) * centre v (z j)) ≤
      T.rim v - plain d u * plain d v + 4*δ := by
  let U := plain d u
  let V := plain d v
  have hb (j) : centre u (z j) * centre v (z j) ≤
      arc (v (z j)) + δ - U*v (z j) - V*u (z j) + U*V := by
    unfold centre U V
    linarith only [point_bound (hv.ok.2 _) hδ (ht j)]
  have hg := expect_le_expect (s:=univ) fun j _ => hb j
  simp only [expect_add_distrib,expect_sub_distrib,expect_const univ_nonempty,←mul_expect,U,V] at hg
  obtain ⟨x,y⟩ := mean_mem hu.ok
  obtain ⟨x',y'⟩ := mean_mem hv.ok
  linarith only [hg,hv.arc_le,mul_le_mul_of_nonneg_left hu.avg x',
    mul_le_mul_of_nonneg_left hv.avg x, mul_le_of_le_one_right hδ.le y,
    mul_le_of_le_one_right hδ.le y']

lemma Read.moment (hu : Read T S δ z u) :
    (𝔼 i, (centre u (z i)^2 + S.side u (z i)^2)) ≤ S.sigma u + 2*δ := by
  rw [expect_add_distrib]
  unfold Sheet.sigma
  linarith only [hu.second,hu.side]

lemma Read.side_cs (hu : Read T S δ z u) (hv : Read T S δ z v) :
    (𝔼 i, S.side u (z i) * S.side v (z i)) ≤
      √(S.mixed u + δ) * √(S.mixed v + δ) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hs := expect_nonneg (s:=univ) fun i _ => sq_nonneg (S.side u (z i))
  have ht := expect_nonneg (s:=univ) fun i _ => sq_nonneg (S.side v (z i))
  rw [mul_pow,sq_sqrt (hs.trans hu.side),sq_sqrt (ht.trans hv.side)]
  exact (expect_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul hu.side hv.side ht (hs.trans hu.side))

def border (T : Gauge) (S : Sheet d) (δ : ℝ) (u v : Fin d → ℝ) :=
  max 0 (min (T.rim u) (T.rim v) - plain d u * plain d v + 4*δ +
     √(S.mixed u + δ) * √(S.mixed v + δ))

lemma Read.dot [NeZero m] (hu : Read T S δ z u) (hv : Read T S δ z v)
    (hδ : 0 < δ) (ht : ∀ j, u (z j)^2 + v (z j)^2 ≤ 1+δ^2) :
    (𝔼 i, (centre u (z i)*centre v (z i) + S.side u (z i)*S.side v (z i))) ≤
      border T S δ u v := by
  rw [expect_add_distrib]
  refine le_max_of_le_right (add_le_add ?_ (hu.side_cs hv))
  rw [← min_sub_sub_right,← min_add_add_right]
  refine le_min ?_ (hu.cross hv hδ ht)
  simpa only [mul_comm] using hv.cross hu hδ (fun j => by rw [add_comm];exact ht j)

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaTrace -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}

variable {B : ∀ d, Sheet d} {T : Gauge} {u v : Fin d → ℝ}
    {z : Fin m → Fin d} {S : Sheet d}

lemma wave_pair (S : Sheet d) (hu : valid u) (hv : valid v) :
    (𝔼 i, square (S.wave u) i * square (S.wave v) i) ≤ S.sigma u * S.sigma v := by
  rw [square_pair]
  exact (expect_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul (S.wave_le hu) (S.wave_le hv)
    (expect_nonneg fun _ _ => sq_nonneg _) (S.sigma_mem hu).1)

def Sheet.pay (S : Sheet d) (δ : ℝ) (u : Fin d → ℝ) :=
  (S.sigma u + 2*δ)*S.sigma u ^ 2

def joint (T : Gauge) (S : Sheet d) (δ : ℝ) (u v : Fin d → ℝ) :=
  border T S δ u v * (S.sigma u * S.sigma v)

lemma Read.term (hu : Read T S δ z u) (hδ : 0 < δ) (a : ℝ) :
    a^2*(𝔼 i, (centre u (z i)^2 + S.side u (z i)^2))*
       (𝔼 j, square (S.wave u) j^2) ≤ a^2 * S.pay δ u := by
  rw [Sheet.pay, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu.moment (S.norm_le hu.ok)
    (expect_nonneg fun _ _ => sq_nonneg _)
    (add_nonneg (S.sigma_mem hu.ok).1 (by positivity))) (sq_nonneg _)

lemma Read.inter [NeZero m] (hu : Read T S δ z u) (hv : Read T S δ z v)
    (hδ : 0 < δ) (ht : ∀ j, u (z j)^2 + v (z j)^2 ≤ 1+δ^2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*a*b*(𝔼 i, (centre u (z i)*centre v (z i) + S.side u (z i)*S.side v (z i)))*
       (𝔼 j, square (S.wave u) j*square (S.wave v) j) ≤ 2*a*b*joint T S δ u v := by
  rw [joint,mul_assoc (2*a*b)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hu.dot hv hδ ht) (wave_pair S hu.ok hv.ok)
    (by rw [square_pair];exact sq_nonneg _) (le_max_left ..)) (by positivity)

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaPay -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}

variable {B : ∀ d, Sheet d} {T : Gauge} {u v : Fin d → ℝ}
    {z : Fin m → Fin d} {S : Sheet d}

lemma optimise {x y : ℝ} (hδ : 0 < δ) (hf : ∀ h : ℝ, 0 ≤ h →
    2*h*x ≤ h^2*(1+δ) + y) :
    max 0 x ^ 2 ≤ (1+δ)*y := by
  rcases le_total x 0 with hu|hu
  · rw [max_eq_left hu]
    have : 0 ≤ y := by simpa using hf 0 le_rfl
    rw [sq, zero_mul]
    positivity
  rw [max_eq_right hu]
  have hp : 0 < 1+δ := by positivity
  have hh := hf (x/(1+δ)) (by positivity)
  field_simp at hh
  linarith only [hh]

def Charge (T : Gauge) (S : Sheet d) (δ : ℝ) (u v : Fin d → ℝ) :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    max 0 (a*(S.value u - 4*δ) + b*(S.value v - 4*δ)) ^ 2 ≤
    (1+δ)*(a^2*S.pay δ u + b^2*S.pay δ v + 2*a*b*joint T S δ u v)

theorem Read.charge [NeZero m] (hu : Read T S δ z u) (hv : Read T S δ z v)
    (hδ : 0 < δ) (ht : ∀ j, u (z j)^2 + v (z j)^2 ≤ 1+δ^2) :
    Charge T S δ u v := by
  intro a b ha hb
  apply optimise hδ
  intro h hh
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hu.score ha)
      (mul_le_mul_of_nonneg_left hv.score hb)) (by positivity : 0 ≤ 2*h)).trans ?_
  simp only [← add_assoc]
  exact (S.K.project (centre u) (S.side u) (centre v) (S.side v)
      (square (S.wave u)) (square (S.wave v)) z a b h).trans
    (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hu.weight (sq_nonneg _)) (hu.term hδ a))
      (hv.term hδ b)) (hu.inter hv hδ ht ha hb))

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaChoir -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}

def misses (T : Gauge) (B : ∀ d, Sheet d) (δ : ℝ) : Clash :=
  fun {d n} u v => ∃ h : n = d, ¬Charge T (B d) δ u (h ▸ v)

lemma proved (T : Gauge) (B : ∀ d, Sheet d) (hδ : 0 < δ) :
    (scan B).conclusive δ (misses T B δ) := by
  intro d m _ u v z hu hv h₁ h₂ ht h
  exact h.choose_spec ((read T hδ hu h₁).charge (read T hδ hv h₂) hδ ht)

def contest (T : Gauge) (S U : Sheet d) (u v : Fin d → ℝ) :=
  Charge T S 0.0000000001 u v ∧ Charge T U 0.0000000001 u v

def tests (σ : Law) (A : Input) (c : ℕ → ℝ) (T : Gauge) (B L : ∀ d, Sheet d) :
    Clash := either (either (menuTests σ A c T 0.00000009)
      (misses T B 0.0000000001)) (misses T L 0.0000000001)

theorem agreed (σ : Law) (A : Input) (c : ℕ → ℝ) (T : Gauge) (B L : ∀ d, Sheet d) :
    Choir ρ (tests σ A c T B L) := by
  exact Choir.extend (Choir.extend
    (Choir.trials ρ σ A c T (by norm_num) (by norm_num))
      (proved T B (by norm_num)) (by norm_num) (by norm_num))
    (proved T L (by norm_num)) (by norm_num) (by norm_num)

def blank (d : ℕ) : Sheet d where
  K := ⟨fun _ _ => 0,fun _ _ => 0⟩
  side := fun _ _ => 0
  wave := fun u => centre u
  mass_le := by simp [Kernel.mass]
  side_le := by intros;norm_num
  wave_le := by
    intro u hu
    have : NeZero d := ⟨hu.1⟩
    simp [centre_eq]

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaBillet -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}
open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

open Mulberry (Gauge)

-- Choices for a single row and length. Only the data at this length enter.
structure Billet (d : ℕ) where
  rho : Law
  tax : Law
  sigma : Law
  field : Input
  width : ℕ → ℝ
  gauge : Gauge
  raw : Sheet d
  filtered : Sheet d
  amount : ℝ
  slope : ℝ
  flat : ℝ
  net : (Fin d → ℝ) → ℝ
  pos : 0 ≤ amount
  rate : 0 ≤ slope
  floor : 0 ≤ flat
  cap : ∀ u, fair u → net u ≤ 1
  pair : ∀ u v, fair u → fair v → selected rho d u < net u → 0 < net v →
    selected rho d v < net u * selected rho d v + (1-selected rho d u) * net v →
    contest gauge raw filtered u v → menuTests sigma field width gauge 0.00000009 u v

namespace Billet
variable (T : Billet d)

def quote := T.amount * 2.2043 + T.slope * 1.27101 + T.flat * 4.09754

def score (u : Fin d → ℝ) :=
  T.amount * T.net u + T.slope * trimmed T.tax d u + T.flat

def Works (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (K c : ℝ) :=
  T.quote ≤ c ∧ ∀ u, fair u → Fits h b K u (T.score u)

def constant (d : ℕ) (x : ℝ) (hx : 0 ≤ x) : Billet d where
  rho := uniform
  tax := uniform
  sigma := uniform
  field := fun _ _ => 0
  width := fun _ => 0
  gauge := ⟨fun _ _ => 0,by intros; simp⟩
  raw := blank d
  filtered := blank d
  amount := 0
  slope := 0
  flat := x
  net := fun _ => 0
  pos := le_rfl
  rate := le_rfl
  floor := hx
  cap := fun _ _ => zero_le_one
  pair := fun _ _ _ _ _ ht => False.elim (lt_irrefl _ ht)

instance : Inhabited (Billet d) := ⟨constant d 0 le_rfl⟩

end Billet

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaThree -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}
open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

open Mulberry (Gauge)

namespace Billet
variable (T : ∀ d, Billet d)

def highLaw := chain (fun d => (T d).rho)
def taxLaw := chain (fun d => (T d).tax)
def screenLaw := chain (fun d => (T d).sigma)
def scanner : Gauge :=
  ⟨fun d => (T d).gauge.field d,fun d _ => (T d).gauge.unit d⟩
def ban : Clash := tests (screenLaw T) (fun d => (T d).field d) (fun d => (T d).width d)
  (scanner T) (fun d => (T d).raw) (fun d => (T d).filtered)
def activeNet : Program := fun d u => if fair u then (T d).net u else 0

theorem approved : Choir (highLaw T) (ban T) :=
  agreed _ _ _ _ _ _ _

theorem shared : Shareable (highLaw T) 1 (activeNet T) (ban T) := by
  refine ⟨zero_lt_one,?_⟩
  intro d u v hu _ h₁ h₂ h₃
  rw [one_mul] at h₁ h₃
  have hf : fair u := by
    by_contra hx
    rw [show activeNet T d u = 0 from ite_eq_right hx] at h₁
    exact not_lt.mpr (hu.select _).1 h₁
  have hg : fair v := by
    by_contra hx
    rw [show activeNet T d v = 0 from ite_eq_right hx] at h₂
    exact lt_irrefl _ h₂
  simp only [activeNet,ite_eq_left hf,ite_eq_left hg] at h₁ h₂ h₃
  by_cases hj : Charge (T d).gauge (T d).raw 0.0000000001 u v
  · by_cases hk : Charge (T d).gauge (T d).filtered 0.0000000001 u v
    · exact Or.inl (Or.inl ((T d).pair _ _ hf hg h₁ h₂ h₃ ⟨hj,hk⟩))
    exact Or.inr ⟨rfl,hk⟩
  exact Or.inl (Or.inr ⟨rfl,hj⟩)

def firstTool := Choir.tool (approved T) (shared T)

lemma firstTool_le {u : Fin d → ℝ} (hu : fair u) :
    (T d).net u ≤ (firstTool T).tag.test d u := by
  have he : activeNet T d u = (T d).net u := ite_eq_left hu
  have hh := Choir.covers (approved T) (shared T) u hu.1 (he.trans_le ((T d).cap u hu))
  rw [one_mul,he] at hh
  exact hh

def tools : Fin 3 → Tool := ![firstTool T,taxTool (taxLaw T),lump]

def collection := univ.image (fun i => (tools T i).tag)

end Billet

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaPlan -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}
open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

open Mulberry (Gauge)

namespace Billet
variable (T : ∀ d, Billet d)

theorem applyAt (hw : (T d).Works h b K c) :
    Mix d h b (collection T) K c := by
  let w : Fin 3 → ℝ := ![(T d).amount,(T d).slope,(T d).flat]
  apply pool (L:=tools T) (fun i => mem_image_of_mem (fun j => (tools T j).tag) (mem_univ i)) w
  · intro i
    fin_cases i
    · exact (T d).pos
    · exact (T d).rate
    exact (T d).floor
  · rw [Fin.sum_univ_three]
    exact hw.1
  intro u hu
  apply Fits.more (hw.2 u hu)
  rw [Fin.sum_univ_three]
  change (T d).score u ≤ (T d).amount * (firstTool T).tag.test d u +
      (T d).slope * trimmed (T d).tax d u + (T d).flat * 1
  rw [mul_one]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (firstTool_le T hu)
    (T d).pos) le_rfl) le_rfl

end Billet

def BilletPlan (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (M : Accounts) (K : ℝ), 1 ≤ K ∧
    ∀ᶠ q in atTop, (𝔼 b, M.price q b) ≤ A * (𝔼 b, Briar.mass q.factorial (M.co q) b) + ε ∧
      ∀ b, ∃ T : Billet q.factorial, T.Works (M.co q) b K (M.price q b)

theorem BilletPlan.mixed (h : BilletPlan A) : MixedPlan A := by
  intro ε hε
  obtain ⟨M,K,hK,hp⟩ := h ε hε
  refine ⟨M,K,hK,hp.mono (fun _ h => h.1),?_⟩
  intro x
  let G (q d : ℕ) (T : Billet d) := T.Works (M.co q) (x q) K (M.price q (x q))
  let T (d : ℕ) := Classical.epsilon (G (indexAt d) d)
  refine ⟨Billet.collection T,?_⟩
  filter_upwards [hp,eventually_gt_atTop 1] with q hq hq'
  apply Billet.applyAt T
  change G q _ (Classical.epsilon (G (indexAt q.factorial) _))
  rw [indexAt_fact hq']
  exact Classical.epsilon_spec (hq.2 (x q))

theorem BilletPlan.frozen (h : BilletPlan A) (ha : 0 ≤ A) (hA : A < 7/8) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) := by
  obtain ⟨t,ht,he⟩ : ∃ t : ℝ, 0 < t ∧ A+t*4.09754 < 7/8 := ⟨(7/8-A)/5,by linarith,by linarith⟩
  exact (h.mixed.rates ht).frozen (by positivity) he

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaSpring -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}

open scoped NNReal
variable (σ : Equiv.Perm I) (f g : I → ℝ)

def spring (i : I) := √(3/4:ℝ)*(f i - f (σ i))

lemma spring_sq :
    (𝔼 i, spring σ f i ^ 2) = (3/4)*Tamarack.rough σ f := by
  simp only [spring,mul_pow,sq_sqrt (by norm_num : 0 ≤ (3/4:ℝ)),
    ←mul_expect,Tamarack.rough]

lemma spring_energy :
    (𝔼 i, f i^2) + (𝔼 i, spring σ f i^2) = Tamarack.energy σ f := by
  rw [spring_sq,Tamarack.energy]

lemma spring_driven :
    (𝔼 i, Holly.drive (1/2) σ f i ^ 2) =
      (𝔼 i, f i^2) + (𝔼 i, spring σ f i^2) := by
  rw [Holly.identity,spring_energy,Tamarack.energy,Holly.load,Holly.rate]
  norm_num

lemma spring_inner :
    (𝔼 i, Holly.drive (1/2) σ f i * Holly.drive (1/2) σ g i) =
      (𝔼 i, f i*g i) + (𝔼 i, spring σ f i*spring σ g i) := by
  have h := spring_driven σ (f+g)
  have he (i : I) : spring σ (f+g) i = spring σ f i + spring σ g i := by
    simp only [spring,Pi.add_apply]
    ring
  simp only [he,map_add,Pi.add_apply,add_sq,expect_add_distrib,mul_assoc,←mul_expect] at h
  linarith only [h,spring_driven σ f,spring_driven σ g]

def back (f : I → ℝ) := Holly.mask (1/2) σ (Holly.mask (1/2) σ.symm f)

lemma spring_pair :
    (𝔼 i, f i*g i) = (𝔼 i, back σ f i*g i) + (𝔼 i, spring σ (back σ f) i*spring σ g i) := by
  rw [←spring_inner,Holly.adjoint,back,Holly.right,Holly.right]

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaReturn -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}

open scoped NNReal
variable (σ : Equiv.Perm I) (f g : I → ℝ)

lemma spring_bound :
    (𝔼 i, back σ f i ^ 2) + (𝔼 i, spring σ (back σ f) i ^ 2) ≤
      (𝔼 i, Tamarack.mask σ.symm f i ^ 2) := by
  have hh := Tamarack.one_bound σ (back σ f) f
  rw [spring_pair σ f (back σ f)] at hh
  simp only [←sq] at hh
  rw [spring_energy] at hh ⊢
  rcases (Tamarack.energy_nn σ (back σ f)).eq_or_lt with h|h
  · rw [←h]
    exact expect_nonneg fun _ _ => sq_nonneg _
  rw [sq] at hh
  exact le_of_mul_le_mul_right hh h

def pre (f : I → ℝ) := (Tamarack.recover σ f).choose

lemma pre_eq : Tamarack.mask σ (pre σ f) = f := (Tamarack.recover σ f).choose_spec.1
lemma pre_le : (𝔼 i, pre σ f i ^ 2) ≤ Tamarack.energy σ f :=
  (Tamarack.recover σ f).choose_spec.2.2

def head (f : I → ℝ) := back σ (pre σ.symm f)

lemma head_bound :
    (𝔼 i, head σ f i ^ 2) + (𝔼 i, spring σ (head σ f) i ^ 2) ≤ (𝔼 i, f i ^ 2) := by
  simpa only [head,pre_eq] using spring_bound σ (pre σ.symm f)

lemma head_pair :
    (𝔼 i, f i * pre σ g i) =
    (𝔼 i, head σ f i * g i) + (𝔼 i, spring σ (head σ f) i * spring σ g i) := by
  rw [head,←spring_pair]
  have he := Tamarack.twin σ (pre σ.symm f) (pre σ g)
  rw [pre_eq,pre_eq] at he
  exact he.symm

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BilobaChannel -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}

open scoped NNReal
variable (σ : Equiv.Perm I) (f g : I → ℝ)

variable (K : J × I → ℝ)

def channel : Kernel I J where
  l i j := head σ (fun t => K (j,t)) i
  r i j := spring σ (head σ (fun t => K (j,t))) i

lemma channel_norm :
    (𝔼 i, (channel σ K).mass i) ≤ 𝔼 p, K p ^ 2 := by
  rw [←univ_product_univ,expect_product]
  simp only [Kernel.mass,expect_add_distrib,channel]
  rw [expect_comm, expect_comm (f:=fun i j =>
    spring σ (head σ (fun t => K (j,t))) i ^ 2)]
  rw [←expect_add_distrib]
  exact expect_le_expect fun j _ => head_bound σ (fun t => K (j,t))

lemma channel_value (g : J → ℝ) :
    (𝔼 i, (channel σ K).score f (spring σ f) g i) =
      𝔼 p, K p * (g p.1 * pre σ f p.2) := by
  rw [←univ_product_univ,expect_product]
  simp only [Kernel.score,channel,mul_expect,←expect_add_distrib]
  rw [expect_comm]
  refine expect_congr rfl ?_
  intro j _
  have ht := congrArg (fun x => x * g j) (head_pair σ (fun t => K (j,t)) f)
  simp only [add_mul,expect_mul,←expect_add_distrib] at ht
  refine Eq.trans ?_ (ht.symm.trans ?_)
  · exact expect_congr rfl fun i _ => by ring
  exact expect_congr rfl fun i _ => by ring

def level : Kernel I J where
  l i j := K (j,i)
  r _ _ := 0

lemma level_norm : (𝔼 i, (level K).mass i) = 𝔼 p, K p ^ 2 := by
  rw [←univ_product_univ,expect_product]
  simp only [Kernel.mass,level,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    show (𝔼 _ : J, (0:ℝ)) = 0 by simp,add_zero]
  exact expect_comm ..

lemma level_value (g : J → ℝ) :
    (𝔼 i, (level K).score f (fun _ => 0) g i) = 𝔼 p, K p * (g p.1 * f p.2) := by
  rw [←univ_product_univ,expect_product]
  simp only [Kernel.score,level,zero_mul,show (𝔼 _ : J, (0:ℝ)) = 0 by simp,add_zero,mul_expect]
  rw [expect_comm]
  exact expect_congr rfl fun j _ => expect_congr rfl fun i _ => by ring

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end
