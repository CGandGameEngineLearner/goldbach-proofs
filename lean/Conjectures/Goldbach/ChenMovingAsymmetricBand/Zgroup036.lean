import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup035
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup001
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowPrimeBlock
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup032
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup021

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeClass
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {q : ℕ} [NeZero q] {a : ZMod q}

def residue (a : ZMod q) (n : ℕ) : ℂ :=
    (if (n:ZMod q)=a then 1 else 0) - (1:DirichletCharacter ℂ q) (n:ZMod q)/q.totient

theorem project (ha : IsUnit a) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (χ (n:ZMod q) -
      if χ=1 then (1:DirichletCharacter ℂ q) (n:ZMod q) else 0) =
      (q.totient:ℂ) * residue a n := by
  have hai : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a,(ZMod.inv_mul_of_unit _ ha).symm⟩
  have ht := Nat.totient_pos.mpr (NeZero.pos q)
  have h : (q.totient:ℂ)≠0 := by exact_mod_cast ht.ne'
  simp only [mul_sub,sum_sub_distrib,DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha,
    residue,mul_div_cancel₀ _ h]
  congr 1
  · by_cases he : (n:ZMod q) = a
    · simp [he]
    · simp [he,Ne.symm he]
  · simp [mul_ite,MulChar.one_apply hai]

variable {α : Type*} {U : Finset α} {n : α → ℕ} {w : α → ℂ} {A : ℝ}

theorem project_sum (ha : IsUnit a) (hA : 0≤A)
    (h : ∀ χ : DirichletCharacter ℂ q,χ≠1 → ‖∑ i∈U,χ (n i : ZMod q) * w i‖≤A) :
    ‖∑ i∈U,residue a (n i) * w i‖≤A := by
  have ht : (0:ℝ)<q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  apply le_of_mul_le_mul_left _ ht
  conv_lhs => rw [←Complex.norm_natCast (q.totient),←norm_mul,mul_sum]
  simp_rw [←mul_assoc,←project ha,sum_mul,mul_assoc]
  rw [sum_comm]
  have hh : ∑ _χ : DirichletCharacter ℂ q,A=q.totient*A := by
    rw [sum_const,card_univ,AP.character_count,nsmul_eq_mul]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ _χ : DirichletCharacter ℂ q,A) ?_ hh.le)
  refine sum_le_sum fun χ _ => ?_
  rw [←mul_sum,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  by_cases hh : χ=1
  · subst χ;simpa using hA
  · simp only [ite_eq_right hh,sub_zero]
    exact h χ hh

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeRows
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

structure Line where
  q : ℕ
  nz : NeZero q
  a : ZMod q
  unit : IsUnit a
  z : ℂ

instance (r : Line) : NeZero r.q := r.nz

variable {α β : Type*} {U : Finset α} {V : Finset β} {n : α → ℕ}
  {w : α → ℂ} {A Q Z : ℝ} {N : ℕ} {r : β → Line}

def modulation (V : Finset β) (r : β → Line) (n : ℕ) :=
  ∑ j∈V,(r j).z * residue (r j).a n

def rows (V : Finset β) (r : β → Line) (w : α → ℂ) (n : α → ℕ) :=
  fun i => modulation V r (n i) * w i

def Nonprincipal (U : Finset α) (n : α → ℕ) (w : α → ℂ)
    (N : ℕ) (Q A : ℝ) :=
  ∀ (q : ℕ) [NeZero q], (q:ℝ)≤Q → ∀ (χ : DirichletCharacter ℂ q),χ≠1 →
    ∀ m : ℤ,radius N m →
    ‖∑ i∈U,χ (n i : ZMod q) * (w i * wave m (log (n i)))‖≤A

theorem use_twist (hf : ∀ i∈U,0<n i) (h : Nonprincipal U n w N Q A)
    (hA : 0≤A) (hc : ∀ j∈V,((r j).q:ℝ)≤Q) (hz : ∑ j∈V, ‖(r j).z‖ ≤ Z)
    {Y : ℝ} (hy : 0<Y) :
    Modest U (rows V r w n) (time n Y) N (Z*A) := by
  intro m hm
  have he : (∑ i∈U,rows V r w n i * wave m (time n Y i)) =
      (∑ i∈U,rows V r w n i * wave m (log (n i))) * conj (wave m (log Y)) := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hn : (n i:ℝ)≠0 := Nat.cast_ne_zero.mpr (hf i hi).ne'
    rw [time,log_div hn hy.ne',wave_sub,mul_assoc]
  rw [he,norm_mul,RCLike.norm_conj,wave_unit,mul_one]
  simp only [rows,modulation,sum_mul,mul_assoc]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hz hA))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [←mul_sum,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (project_sum (r j).unit hA (fun χ hχ => h _ (hc j hj) χ hχ _ hm)) (norm_nonneg _)

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeAbel
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

theorem next_sum {l t : ℕ} (hl : l≤t) (f : ℕ → ℂ) :
    ∑ i∈Ioc l (t+1),f i = ∑ i∈Ioc l t,f i + f (t+1) := by
  rw [show Ioc l (t+1)=insert (t+1) (Ioc l t) by ext;simp;omega,
    sum_insert (by simp),add_comm]

theorem abel {l t : ℕ} {A : ℝ} (hl : 1≤l) (ht : l≤t)
    (f : ℕ → ℂ) (h : ∀ k,l≤k → k≤t → ‖∑ i∈Ioc l k,f i‖≤A) :
    ‖∑ i∈Ioc l t, (log i:ℂ) * f i‖≤2*log t*A := by
  have step : ∀ k, l≤k → k≤t →
      ‖(log k:ℂ)*(∑ i∈Ioc l k,f i)-(∑ i∈Ioc l k, (log i:ℂ) * f i)‖≤ log k*A := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro he
      have ha := h l le_rfl he
      simp only [Ioc_self,sum_empty,norm_zero] at ha
      simpa only [Ioc_self,sum_empty,mul_zero,sub_zero,norm_zero] using mul_nonneg (log_natCast_nonneg l) ha
    | succ k hk ih =>
      intro he
      have h₁ := h _ hk (by omega)
      have hm := log_le_log (show 0<(k:ℝ) by exact_mod_cast (show 0<k by omega)) (Nat.cast_le.mpr (Nat.le_succ k))
      rw [next_sum hk,next_sum hk,
        show ∀ z t s w : ℂ, z*(t+s)-(w+z*s)=(log k:ℂ)*t-w+(z-(log k:ℂ))*t by intros;ring]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hm)]
      exact (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left h₁
        (sub_nonneg.mpr hm))).trans_eq (by ring)
  have he := norm_le_norm_sub_add (∑ i∈Ioc l t,(log i:ℂ)*f i)
    ((log t:ℂ)*(∑ i∈Ioc l t,f i))
  rw [norm_sub_rev,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (log_natCast_nonneg t)] at he
  exact he.trans ((add_le_add (step t ht le_rfl) (mul_le_mul_of_nonneg_left (h t ht le_rfl)
    (log_natCast_nonneg t))).trans_eq (by ring))

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeTuple
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

open StepWindowPrimeBlock StepWindowExactEndpoints StepWindowRectangularMellin

theorem riemann : GRH := by
  intro q _ χ s h₁ h₂ h
  exact LFunction_eq_zero_re q χ s h₁ h₂ h

theorem wave_eq (m : ℤ) (x : ℝ) :
    wave m (log x) = StepWindowRectangularMellin.twist (-(m:ℝ)) x := by
  unfold wave StepWindowRectangularMellin.twist
  push_cast
  ring_nf

variable {k : ℕ}

def block (a b : Fin k → ℝ) :=
  Fintype.piFinset (fun i => primeIco (a i) (b i))
def item (p : Fin k → ℕ) := ∏ i, p i
def error (C X : ℝ) (k : ℕ) := (C*(1+log (2*X))^3)^k * sqrt X

theorem item_pos {a b : Fin k → ℝ} {p : Fin k → ℕ} (hp : p∈block a b) :
    0< item p := prod_pos fun i _ =>
      ((mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2.1).pos

theorem rectangular :
    ∃ C : ℝ,1≤C ∧ ∀ (k : ℕ) (N : ℕ) (X : ℝ) (Y a b : Fin k → ℝ),
    0<k → 2≤X → (N:ℝ)≤X →
    (∀ i, 2≤Y i ∧ Y i≤2*X ∧ Y i≤a i ∧ a i≤b i ∧ b i≤2*Y i) →
    (∏ i,Y i)≤X →
    Nonprincipal (block a b) item (fun _ => 1) N X (error C X k) := by
  obtain ⟨C,hc,h⟩ := rectangle_bound riemann
  refine ⟨C,hc,?_⟩
  intro k N X Y a b hk hx hn hy hp q _ hq χ hχ m hm
  have hl : |(m:ℝ)|≤2*N := by exact_mod_cast (show |m|≤2*(N:ℤ) from hm)
  have ht : |-(m:ℝ)|≤8*X^3 := by
    rw [abs_neg]
    nlinarith [one_le_pow₀ (show 1≤X by linarith) (n:=2)]
  have e := h k q χ X 2 (-(m:ℝ)) Y a b hk hx le_rfl hq ht hy hp
  simp only [ite_eq_right hχ,sub_zero,add_zero] at e
  have hr := atom_product q χ (-(m:ℝ)) (fun i => primeIco (a i) (b i))
    (fun i p h => ((mem_filter.mp h).2.1).ne_zero)
  change ‖∏ i,prime q χ _ (a i) (b i)‖ ≤ _ at e
  unfold prime at e
  rw [←hr] at e
  apply le_trans _ e
  refine le_of_eq (congrArg norm (sum_congr rfl fun p _ => ?_))
  simp only [item,one_mul,wave_eq,Nat.cast_prod]

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeWeights
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

theorem mixed {l t : ℕ} {A : ℝ} (hl : 1≤l) (ht : l≤t)
    (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖≤1)
    (h : ∀ k,l≤k → k≤t → ‖∑ i∈Ioc l k with i.Prime,f i‖≤A) :
    ‖∑ i∈Ioc l t, (vonMangoldt i:ℂ) * f i‖ ≤ 2*log t*A+2*sqrt t*log t := by
  have hi := abel hl ht (fun i => if i.Prime then f i else 0)
    (by intro k hk he; rw [←sum_filter];exact h k hk he)
  simp only [mul_ite,mul_zero,←sum_filter] at hi
  rw [←sum_filter_add_sum_filter_not (Ioc l t) Nat.Prime]
  apply (norm_add_le ..).trans
  refine add_le_add (le_trans ?_ hi) ?_
  · apply le_of_eq
    exact congrArg norm (sum_congr rfl fun i h => by rw [vonMangoldt_apply_prime (mem_filter.mp h).2])
  have he := Chebyshev.psi_sub_theta_le (x:=(t:ℝ)) (Nat.one_le_cast.mpr (hl.trans ht))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at he
  refine (norm_sum_le ..).trans (le_trans ?_ he)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun i => vonMangoldt i)
    (filter_subset_filter (fun n : ℕ => ¬ n.Prime)
      (show Ioc l t⊆Ioc 0 t from fun n hn =>
        mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hn).1;omega,(mem_Ioc.mp hn).2⟩))
    (fun _ _ _ => vonMangoldt_nonneg))
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (hf i)

def mangoldt (n : ℕ) := (vonMangoldt n:ℂ)
def fee (C X : ℝ) := 2*log X*error C X 1 + 2*sqrt X*log X

theorem prime_power : ∃ C : ℝ,0<C ∧ ∀ (X : ℝ) (N l t : ℕ),
    2≤l → l≤t → t≤2*l → (t:ℝ)≤X → (N:ℝ)≤X →
    Nonprincipal (Ioc l t) id mangoldt N X (fee C X) := by
  obtain ⟨C,hc,h⟩ := Conjectures.Goldbach.StepWindowOwnedGrhSingleMellinMainTerm riemann
  refine ⟨C,hc,?_⟩
  intro X N l t hl ht hl' hx hn q _ hq χ hχ m hm
  have hlr : (2:ℝ)≤l := by exact_mod_cast hl
  have hle : (l:ℝ) ≤ X := (Nat.cast_le.mpr ht).trans hx
  have hx' := hlr.trans hle
  have hm' : |(m:ℝ)|≤2*N := by exact_mod_cast (show |m|≤2*(N:ℤ) from hm)
  have ht' : |-(m:ℝ)|≤8*X^3 := by
    rw [abs_neg]
    nlinarith [one_le_pow₀ (show 1≤X by linarith) (n:=2)]
  let f := fun i : ℕ => χ (i:ZMod q) * wave m (log i)
  have hf : ∀ i,‖f i‖≤1 := by
    intro i
    unfold f
    rw [norm_mul,wave_unit,mul_one]
    exact χ.norm_le_one _
  have he (k : ℕ) (h₁ : l≤k) (h₂ : k≤t) :
      ‖∑ i∈Ioc l k with i.Prime,f i‖ ≤ error C X 1 := by
    have h₃ := h X l l k (-(m:ℝ)) q χ hx' hlr (by linarith) le_rfl (Nat.cast_le.mpr h₁)
      (by exact_mod_cast h₂.trans hl') hq ht'
    simp only [Nat.floor_natCast,ite_eq_right hχ,sub_zero] at h₃
    simp only [f,wave_eq,StepWindowRectangularMellin.twist]
    refine h₃.trans ?_
    rw [error,pow_one,mul_right_comm]
    have hlx : 0≤log (2*X) := log_nonneg (by linarith)
    gcongr
  refine le_trans ?_ ((mixed (l:=l) (t:=t) (by omega) ht f hf he).trans ?_)
  · exact le_of_eq (congrArg norm (sum_congr rfl (fun i _ => by simp only [id,mangoldt,f];ring)))
  · have hp : (0:ℝ)<t := by linarith [(Nat.cast_le.mpr ht : (l:ℝ)≤t)]
    have hlog : 0≤log X := log_nonneg (by linarith)
    have hlog' : 0≤log (2*X) := log_nonneg (by linarith)
    unfold fee error
    gcongr

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeBase
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {α : Type*} {U : Finset α} {n : α → ℕ}
  {w : α → ℂ} {A Q X t C D : ℝ} {N : ℕ}

def Slow (U : Finset α) (n : α → ℕ) (w : α → ℂ)
    (N : ℕ) (Q A : ℝ) :=
  ∀ (q : ℕ) [NeZero q], (q:ℝ)≤Q → ∀ (χ : DirichletCharacter ℂ q),
    ∀ m : ℤ,radius N m →
    ‖∑ i∈U,χ (n i : ZMod q) * (w i * wave m (log (n i)))‖≤A/(1+|(m:ℝ)|)

def cost := 12/log 2
def cap (C X : ℝ) := C*(1+log (2*X))^3

theorem cost_pos : 0<cost := by
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold cost
  positivity

theorem cap_pos (hc : 0<C) (hx : 2≤X) : 0<cap C X := by
  have hl : 0≤log (2*X) := log_nonneg (by linarith)
  unfold cap
  positivity

open StepWindowRectangularMellin
theorem volume {Y a b : ℝ} (hy : 2≤Y) (hl : Y≤a) (hu : a≤b) (ht : b≤2*Y)
    (m : ℤ) :
    ‖∫ x in Set.Ioc a b, StepWindowRectangularMellin.twist (-(m:ℝ)) x / (Real.log x:ℂ)‖ ≤
      cost*Y/(1+|(m:ℝ)|) := by
  have hl' : 0<log 2 := log_pos one_lt_two
  have he := Conjectures.Goldbach.StepWindowOwnedContinuousMellinDecay Y a b (-(m:ℝ))
    hy hl hu ht
  rw [abs_neg] at he
  refine he.trans (le_trans (b:=12*Y/((1+|(m:ℝ)|)*log 2)) ?_ ?_)
  · exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hy) (by positivity))
  · unfold cost
    exact le_of_eq (by field_simp)

theorem scale_error {m : ℤ} (hm : radius N m) (hh : 1+2*(N:ℝ)≤ sqrt X)
    (hC : 0≤C) :
    C*sqrt X ≤ C*X/(1+|(m:ℝ)|) := by
  have h : |(m:ℝ)| ≤ 2*N := by exact_mod_cast (show |m|≤(2:ℤ)*N from hm)
  have hx : 0≤X := by
    by_contra! he
    rw [sqrt_eq_zero_of_nonpos he.le] at hh
    linarith [abs_nonneg (m:ℝ)]
  rw [le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  exact (mul_le_mul_of_nonneg_left (show 1+|(m:ℝ)|≤ sqrt X by linarith)
    (sqrt_nonneg X)).trans_eq (mul_self_sqrt hx)

theorem slow_wave {m : ℤ} {p q : ℂ} {b : Prop} [Decidable b]
    (h : ‖p - (if b then q else 0)‖≤C/(1+|(m:ℝ)|))
    (hg : ‖q‖≤D/(1+|(m:ℝ)|)) :
    ‖p‖ ≤ (C+D)/(1+|(m:ℝ)|) := by
  rw [add_div]
  refine (norm_le_norm_sub_add p (if b then q else 0)).trans (add_le_add h ?_)
  split
  · exact hg
  · exact norm_zero.trans_le ((norm_nonneg _).trans hg)

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeSlow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

def waveCost (C X : ℝ) := cap C X*X+cost*X
def primeCost (C X : ℝ) := 2*log X*waveCost C X + 2*X*log X

theorem all_weighted : ∃ C : ℝ,0<C ∧ ∀ (X : ℝ) (N l t : ℕ),
    2≤l → l≤t → t≤2*l → (t:ℝ)≤X → (N:ℝ)≤X → 1+2*N≤ sqrt X →
    Slow (Ioc l t) id mangoldt N X (primeCost C X) := by
  obtain ⟨C,hc,h⟩ := Conjectures.Goldbach.StepWindowOwnedGrhSingleMellinMainTerm riemann
  refine ⟨C,hc,?_⟩
  intro X N l t hl ht hl' hx hn hh q _ hq χ m hm
  have hlr : (2:ℝ)≤l := by exact_mod_cast hl
  have hle : (l:ℝ) ≤ X := (Nat.cast_le.mpr ht).trans hx
  have hx' := hlr.trans hle
  have hm' : |(m:ℝ)|≤2*N := by exact_mod_cast (show |m|≤2*(N:ℤ) from hm)
  have ht' : |-(m:ℝ)|≤8*X^3 := by
    rw [abs_neg]
    nlinarith [one_le_pow₀ (show 1≤X by linarith) (n:=2)]
  let f := fun i : ℕ => χ (i:ZMod q) * wave m (log i)
  have hf : ∀ i,‖f i‖≤1 := by
    intro i
    unfold f
    rw [norm_mul,wave_unit,mul_one]
    exact χ.norm_le_one _
  have hpos := cap_pos hc hx'
  have hc' := cost_pos
  have he (k : ℕ) (h₁ : l≤k) (h₂ : k≤t) :
      ‖∑ i∈Ioc l k with i.Prime,f i‖ ≤ waveCost C X/(1+|(m:ℝ)|) := by
    have h₃ := h X l l k (-(m:ℝ)) q χ hx' hlr (by linarith) le_rfl (Nat.cast_le.mpr h₁)
      (by exact_mod_cast h₂.trans hl') hq ht'
    simp only [Nat.floor_natCast] at h₃
    simp only [f,wave_eq,StepWindowRectangularMellin.twist]
    have hs := volume hlr (le_refl _) (show (l:ℝ)≤k from Nat.cast_le.mpr h₁)
      (by exact_mod_cast h₂.trans hl') m
    have he' : C*sqrt l*(1+log (2*X))^3 ≤ cap C X*X/(1+|(m:ℝ)|) := by
      apply le_trans _ (scale_error hm hh hpos.le)
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hle) hpos.le
    exact slow_wave (h₃.trans he') (hs.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle hc'.le) (by positivity)))
  refine le_trans ?_ ((mixed (l:=l) (t:=t) (by omega) ht f hf he).trans ?_)
  · exact le_of_eq (congrArg norm (sum_congr rfl (fun i _ => by simp only [id,mangoldt,f];ring)))
  have hp : (0:ℝ)<t := by linarith [(Nat.cast_le.mpr ht : (l:ℝ)≤t)]
  have hlog := Real.log_le_log hp hx
  have hlog₀ := Real.log_natCast_nonneg t
  have hw : 0≤waveCost C X := by
    have : 0≤X := by linarith
    unfold waveCost
    positivity
  rw [primeCost,add_div,mul_div_assoc,show 2*X*log X/(1+|(m:ℝ)|)=
    2*X/(1+|(m:ℝ)|)*log X by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity))
    (mul_le_mul ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx) (by norm_num)).trans
      (scale_error hm hh (by norm_num : (0:ℝ)≤2))) hlog hlog₀ (by positivity))

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeBox
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

open StepWindowPrimeBlock StepWindowExactEndpoints StepWindowRectangularMellin

theorem model_le {X : ℝ} {k : ℕ} {Y a b : Fin k → ℝ}
    (hk : 0<k) (hy : ∀ i, 2≤Y i ∧ Y i≤2*X ∧ Y i≤a i ∧ a i≤b i ∧ b i≤2*Y i)
    (hp : (∏ i,Y i)≤X) (m : ℤ) :
    ‖∏ i,model (-(m:ℝ)) (a i) (b i)‖ ≤ cost^k*X/(1+|(m:ℝ)|) := by
  have hz := cost_pos
  have hy' : ∀ i,0≤Y i := fun i => le_trans (by norm_num : (0:ℝ)≤2) (hy i).1
  rw [norm_prod]
  apply le_trans (b:=∏ i,cost*Y i/(1+|(m:ℝ)|))
  · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    obtain ⟨h₁,_,h₂,h₃,h₄⟩ := hy i
    rw [model,integral_Ico_eq_integral_Ioc]
    exact volume h₁ h₂ h₃ h₄ m
  rw [prod_div_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin]
  exact div_le_div₀
    (mul_nonneg (pow_nonneg hz.le k) ((prod_nonneg fun i _ => hy' i).trans hp))
    (mul_le_mul_of_nonneg_left hp (by positivity))
    (by positivity) (le_self_pow₀ (by simp) hk.ne')

def boxCost (C X : ℝ) (k : ℕ) := cap C X^k*X+
    (2:ℝ)^k*cap C X^k*X + cost^k*X

theorem all_rectangular :
    ∃ C : ℝ,1≤C ∧ ∀ (k : ℕ) (N : ℕ) (X : ℝ) (Y a b : Fin k → ℝ),
    0<k → 2≤X → (N:ℝ)≤X → 1+2*N≤ sqrt X →
    (∀ i, 2≤Y i ∧ Y i≤2*X ∧ Y i≤a i ∧ a i≤b i ∧ b i≤2*Y i) →
    (∏ i,Y i)≤X →
    Slow (block a b) item (fun _ => 1) N X (boxCost C X k) := by
  obtain ⟨C,hc,h⟩ := rectangle_bound riemann
  refine ⟨C,hc,?_⟩
  intro k N X Y a b hk hx hn hh hy hp q _ hq χ m hm
  have hl : |(m:ℝ)|≤2*N := by exact_mod_cast (show |m|≤2*(N:ℤ) from hm)
  have ht : |-(m:ℝ)|≤8*X^3 := by
    rw [abs_neg]
    nlinarith [one_le_pow₀ (show 1≤X by linarith) (n:=2)]
  have e := h k q χ X 2 (-(m:ℝ)) Y a b hk hx le_rfl hq ht hy hp
  dsimp only at e
  rw [abs_neg] at e
  have hr := atom_product q χ (-(m:ℝ)) (fun i => primeIco (a i) (b i))
    (fun i p h => ((mem_filter.mp h).2.1).ne_zero)
  have hC := cap_pos (show 0<C by linarith) hx
  have hX : 0<X := by linarith
  have hq' : (0:ℝ)≤(2:ℝ)^k*cap C X^k*X/(1+|(m:ℝ)|) := by positivity
  have h₁ := scale_error hm hh (pow_nonneg hC.le k)
  have h₂ : ((2:ℝ)^k-1)*cap C X^k*X/(sqrt 2*(1+|(m:ℝ)|)) ≤
      2^k*cap C X^k*X/(1+|(m:ℝ)|) := by
    have hs : 1≤ sqrt 2 := by norm_num
    gcongr
    · linarith
    · exact le_mul_of_one_le_left (by positivity) hs
  letI : Decidable (χ=1) := FunLike.toDecidableEq χ 1
  have h₃ := slow_wave (p:=∏ i,prime q χ (-(m:ℝ)) (a i) (b i))
      (C:=cap C X^k*X+(2:ℝ)^k*cap C X^k*X)
      (le_trans e (by rw [add_div];exact add_le_add h₁ (by split; exact h₂; exact hq')))
      (model_le hk hy hp m)
  unfold prime at h₃
  rw [←hr] at h₃
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl fun p _ => ?_))) h₃
  simp only [item,one_mul,wave_eq,Nat.cast_prod]

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeTail
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {α β : Type*} {U : Finset α} {V : Finset β} {n : α → ℕ}
  {w : α → ℂ} {A Q Z P B Y : ℝ} {N : ℕ} {r : β → Line}

theorem freq_le {m : ℤ} {F : Finset ℤ} (hN : 0<N)
    (hb : band F (1/(2*(N:ℝ)))) (hm : m∈F) : radius N m := by
  have h := hb m hm
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one] at h
  unfold radius
  exact_mod_cast h

theorem harmonic_cap {F : Finset ℤ} (hn : 0<N)
    (hb : band F (1/(2*(N:ℝ)))) :
    (∑ m∈F,1/(1+|(m:ℝ)|)) ≤ Single.totalToll (finer N) := by
  have ⟨he,hp,hle⟩ := Kernel.fine hn
  have hh : band F (delta N) :=
    fun m hm => (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans (hb m hm)
  apply le_trans _ (Single.sum_toll hp he hh)
  apply sum_le_sum
  intro m _
  by_cases hz : m=0
  · simp [Single.toll,hz]
  · have ha : 0< |(m:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hz)
    rw [Single.toll,ite_eq_right hz,←one_div,←div_eq_mul_one_div]
    exact div_le_div₀ (by norm_num) (by norm_num) ha (by linarith)

theorem Slow.sum (h : Slow U n w N Q A) (hf : ∀ i∈U, 0<n i)
    (hA : 0≤A) (hn : 0<N) (hp : 0≤P) (hy : 0<Y)
    {q : ℕ} [NeZero q] (hq : (q:ℝ)≤Q) (χ : DirichletCharacter ℂ q)
    {F : Finset ℤ} {a : ℤ → ℂ} (hb : band F (1/(2*(N:ℝ)))) (ha : Budget F 4 P a) :
    ‖∑ i∈U,χ (n i:ZMod q) * (w i * poly F a (time n Y i))‖ ≤
      P*A*Single.totalToll (finer N) := by
  simp only [poly,mul_sum]
  rw [sum_comm]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_cap hn hb) (mul_nonneg hp hA))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have he : (∑ i∈U,χ (n i:ZMod q) * (w i * (a m * wave m (time n Y i)))) =
      a m * conj (wave m (log Y)) *
        ∑ i∈U, χ (n i:ZMod q)*(w i*wave m (log (n i))) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [time,log_div (by exact_mod_cast (hf i hi).ne') hy.ne',wave_sub]
    ring
  rw [he,norm_mul,norm_mul,RCLike.norm_conj,wave_unit,mul_one]
  exact (mul_le_mul (ha.max m hm) (h q hq χ m (freq_le hn hb hm))
    (norm_nonneg _) hp).trans_eq (by ring)

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeDiffuse
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {α β : Type*} {U : Finset α} {V : Finset β} {n : α → ℕ}
  {w : α → ℂ} {A Q Z P B Y : ℝ} {N : ℕ} {r : β → Line}

def seen (V : Finset β) (r : β → Line) (x : ℕ) :=
  ∑ j∈V, if (x:ZMod (r j).q)=(r j).a then (r j).z else 0

def actual (V : Finset β) (r : β → Line) (w : α → ℂ) (n : α → ℕ) :=
  fun i => seen V r (n i) * w i

def share (r : Line) := r.z / r.q.totient
def mainPart (V : Finset β) (r : β → Line) (x : ℕ) :=
  ∑ j∈V,share (r j) * (1:DirichletCharacter ℂ (r j).q) (x:ZMod (r j).q)

theorem modulation_eq (V : Finset β) (r : β → Line) (x : ℕ) :
    modulation V r x = seen V r x - mainPart V r x := by
  rw [modulation,seen,mainPart,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [residue,share,mul_sub,mul_ite,mul_one,mul_zero]
  ring

theorem diffuse (h : Slow U n w N Q A) (hf : ∀ i∈U, 0<n i)
    (hA : 0≤A) (hn : 0<N) (hp : 0≤P) (hy : 0<Y)
    (hc : ∀ j∈V,((r j).q:ℝ)≤Q) (hz : ∑ j∈V, ‖share (r j)‖ ≤ Z)
    (h₁ : Diffuse U (actual V r w n) (time n Y) N P B) :
    Diffuse U (rows V r w n) (time n Y) N P
      (B + Z*(P*A*Single.totalToll (finer N))) := by
  intro F a hb ha
  have heu : (0:ℝ)≤Single.totalToll (finer N) := by
    unfold Single.totalToll
    have : (0:ℚ)≤harmonic (finer N) := by unfold harmonic; exact sum_nonneg fun _ _ => by positivity
    positivity
  have hh := h₁ F a hb ha
  simp only [rows,modulation_eq,sub_mul,sum_sub_distrib]
  refine (norm_sub_le ..).trans (add_le_add hh ?_)
  simp only [mainPart,sum_mul,mul_assoc]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hz (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [←mul_sum,norm_mul]
  exact mul_le_mul_of_nonneg_left (h.sum hf hA hn hp hy (hc _ hj) 1 hb ha |>.trans_eq (mul_assoc ..)) (norm_nonneg _)

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeRates
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {ι α β : Type*} {s : Scale ι} {U : ι → Finset α} {V : ι → Finset β}
  {n : ι → α → ℕ} {r : ι → β → Line} {w : ι → α → ℂ}
  {C d u b : ℝ} {Q Y Z R P B : ι → ℝ} {N H l t : ι → ℕ}

theorem rt (hq : Rate s Q 1) : Rate s (fun i => sqrt (Q i)) (1/2) := by
  simp_rw [sqrt_eq_rpow]
  exact (hq.real (1/2)).adjust (by norm_num)

theorem logs (hq : Rate s Q 1) : Rate s (fun i => log (Q i)) 0 :=
  hq.log_base ((hq.grow one_pos).eventually (eventually_ge_atTop _))

theorem cap_rate (hq : Rate s Q 1) (hC : 0<C) : Rate s (fun i => cap C (Q i)) 0 := by
  have h := logs (hq.smul (by norm_num : (0:ℝ)<2))
  exact (((s.fixed zero_lt_one).add h).pow 3 |>.smul hC).adjust (by norm_num)

theorem error_rate (hq : Rate s Q 1) (hC : 0<C) (k : ℕ) :
    Rate s (fun i => error C (Q i) k) (1/2) :=
  (((cap_rate hq hC).pow k).mul (rt hq)).adjust (by ring)

theorem fee_rate (hq : Rate s Q 1) (hC : 0<C) :
    Rate s (fun i => fee C (Q i)) (1/2) := by
  have h := (logs hq).smul (by norm_num : (0:ℝ)<2)
  have h' := (rt hq).smul (by norm_num : (0:ℝ)<2)
  exact ((h.mul (error_rate hq hC 1)).add (h'.mul (logs hq))).adjust (by norm_num)

theorem box_rate (hq : Rate s Q 1) (hC : 0<C) (k : ℕ) :
    Rate s (fun i => boxCost C (Q i) k) 1 := by
  have h := (cap_rate hq hC).pow k
  have h' := h.smul (by positivity : (0:ℝ)<2^k)
  exact (((h.mul hq).add (h'.mul hq)).add (hq.smul (pow_pos cost_pos k))).adjust
    (by simp)

theorem prime_rate (hq : Rate s Q 1) (hC : 0<C) :
    Rate s (fun i => primeCost C (Q i)) 1 := by
  have h := (logs hq).smul (by norm_num : (0:ℝ)<2)
  have h₁ := ((cap_rate hq hC).mul hq).add (hq.smul cost_pos)
  have h₂ := hq.smul (by norm_num : (0:ℝ)<2)
  exact ((h.mul h₁).add (h₂.mul (logs hq))).adjust (by norm_num)

theorem room (hq : Rate s Q 1) (hn : Count s N (1/3)) :
    ∀ᶠ i in s.l,(N i:ℝ)≤Q i ∧ 1+2*(N i:ℝ)≤ sqrt (Q i) ∧ 2≤Q i := by
  have h := (s.fixed zero_lt_one).add (hn.rate.smul (by norm_num : (0:ℝ)<2))
  filter_upwards [hn.rate.lt hq (by norm_num), h.lt (rt hq) (by norm_num),
    (hq.grow one_pos).eventually (eventually_ge_atTop 2)] with i hi hj hk
  exact ⟨hi.le,hj.le,hk⟩

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeRegular
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {ι α β : Type*} {s : Scale ι} {U : ι → Finset α} {V : ι → Finset β}
  {n : ι → α → ℕ} {r : ι → β → Line} {w : ι → α → ℂ}
  {C d u b : ℝ} {Q Y Z R P B : ι → ℝ} {N H l t : ι → ℕ}

def Regular (s : Scale ι) (U : ι → Finset α) (n : ι → α → ℕ)
    (w : ι → α → ℂ) (Q : ι → ℝ) :=
  ∀ N : ι → ℕ, Count s N (1/3) →
    ∃ A D : ι → ℝ, Rate s A (1/2) ∧ Rate s D 1 ∧
      ∀ᶠ i in s.l,(∀ j∈U i,0<n i j) ∧
        Nonprincipal (U i) (n i) (w i) (N i) (Q i) (A i) ∧
        Slow (U i) (n i) (w i) (N i) (Q i) (D i)

theorem vM_regular (hq : Rate s Q 1)
    (h : ∀ᶠ i in s.l,2≤l i ∧ l i≤t i ∧ t i≤2*l i ∧ (t i:ℝ)≤Q i) :
    Regular s (fun i => Ioc (l i) (t i)) (fun _ => id) (fun _ => mangoldt) Q := by
  intro N hn
  obtain ⟨C,hC,h₁⟩ := prime_power
  obtain ⟨D,hD,h₂⟩ := all_weighted
  refine ⟨_,_,fee_rate hq hC,prime_rate hq hD,?_⟩
  filter_upwards [h,room hq hn] with i hs hu
  obtain ⟨hl,ht,ht',hx⟩ := hs
  exact ⟨fun j hj => Nat.zero_lt_of_lt (mem_Ioc.mp hj).1,
    h₁ _ _ _ _ hl ht ht' hx hu.1,h₂ _ _ _ _ hl ht ht' hx hu.1 hu.2.1⟩

theorem tuple_regular {k : ℕ} (hk : 0<k) (hq : Rate s Q 1) {y a c : ι → Fin k → ℝ}
    (h : ∀ᶠ i in s.l,(∀ j, 2≤y i j ∧ y i j≤2*Q i ∧ y i j≤a i j ∧
        a i j≤c i j ∧ c i j≤2*y i j) ∧ (∏ j,y i j)≤Q i) :
    Regular s (fun i => block (a i) (c i)) (fun _ => item) (fun _ _ => 1) Q := by
  intro N hn
  obtain ⟨C,hC,h₁⟩ := rectangular
  obtain ⟨D,hD,h₂⟩ := all_rectangular
  refine ⟨_,_,error_rate hq (zero_lt_one.trans_le hC) k,
    box_rate hq (zero_lt_one.trans_le hD) k,?_⟩
  filter_upwards [h,room hq hn] with i hs hu
  exact ⟨fun _ hp => item_pos hp,h₁ _ _ _ _ _ _ hk hu.2.2 hu.1 hs.1 hs.2,
    h₂ _ _ _ _ _ _ hk hu.2.2 hu.1 hu.2.1 hs.1 hs.2⟩

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeTested
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {ι α β : Type*} {s : Scale ι} {U : ι → Finset α} {V : ι → Finset β}
  {n : ι → α → ℕ} {r : ι → β → Line} {w : ι → α → ℂ}
  {C d u b : ℝ} {Q Y Z R P B : ι → ℝ} {N H l t : ι → ℕ}

def Target (s : Scale ι) (U : ι → Finset α) (V : ι → Finset β)
    (r : ι → β → Line) (w : ι → α → ℂ) (n : ι → α → ℕ)
    (Y : ι → ℝ) (d e : ℝ) :=
  ∀ N : ι → ℕ, Count s N (1/3) →
    ∃ (u b : ℝ) (P B : ι → ℝ), e<u ∧ d+u<1/2 ∧ b<1 ∧
      Rate s P (-u) ∧ Rate s B b ∧
      ∀ᶠ i in s.l, Diffuse (U i) (actual (V i) (r i) (w i) (n i))
        (time (n i) (Y i)) (N i) (P i) (B i)

theorem tested {e : ℝ} (h : Regular s U n w Q)
    (hY : ∀ᶠ i in s.l,0<Y i) (hR : Rate s R d) (hZ : Rate s Z e)
    (hc : ∀ᶠ i in s.l,∀ j∈V i,((r i j).q:ℝ)≤Q i)
    (hr : ∀ᶠ i in s.l,(∑ j∈V i, ‖(r i j).z‖)≤R i)
    (hz : ∀ᶠ i in s.l,(∑ j∈V i, ‖share (r i j)‖)≤Z i)
    (ht : Target s U V r w n Y d e) :
    Tested s U (fun i => rows (V i) (r i) (w i) (n i)) n Y := by
  intro N hN
  obtain ⟨A,D,hA,hD,hh⟩ := h N hN
  obtain ⟨u,b,P,B,he,hu,hb,hP,hB,hg⟩ := ht N hN
  have ht : Rate s (fun i => Single.totalToll (finer (N i))) 0 :=
    ((s.fixed zero_lt_one).add ((fine_rate hN).1.harmonic.smul
      (by norm_num : (0:ℝ)<40))).adjust (max_self _)
  have hv := hB.add (hZ.mul ((hP.mul hD).mul ht))
  refine ⟨u,_,_,_,_,P,?_,?_,hR.mul hA,hv,hP,?_⟩
  · linarith only [hu]
  · exact max_lt hb (by linarith only [he])
  filter_upwards [hY,hN.pos,hP.pos,hA.pos,hD.pos,hc,hr,hz,hh,hg]
    with i hy hn hp ha hd hc hr hz hh hg
  exact ⟨use_twist hh.1 hh.2.1 ha.le hc hr hy,
    diffuse hh.2.2 hh.1 hd.le hn hp.le hy hc hz hg⟩

theorem short_sum {e : ℝ} {M L : ι → ℝ} (h : Regular s U n w Q)
    (hY : ∀ᶠ i in s.l,0<Y i) (hR : Rate s R d) (hZ : Rate s Z e)
    (hc : ∀ᶠ i in s.l,∀ j∈V i,((r i j).q:ℝ)≤Q i)
    (hr : ∀ᶠ i in s.l,(∑ j∈V i, ‖(r i j).z‖)≤R i)
    (hz : ∀ᶠ i in s.l,(∑ j∈V i, ‖share (r i j)‖)≤Z i)
    (hH : Count s H (2/3)) (hL : Rate s L 1) (hM : Rate s M 1)
    (hn : ∀ᶠ i in s.l,∀ j∈U i, s.X i≤3*n i j ∧ (n i j:ℝ)≤3*s.X i)
    (hb : ∀ᶠ i in s.l,(∑ j∈U i, ‖rows (V i) (r i) (w i) (n i) j‖)≤M i)
    (ht : Target s U V r w n Y d e) :
    ∀ᶠ i in s.l, ∀ S : Finset ℕ,
      ∑ T∈S, ‖windows (U i) (rows (V i) (r i) (w i) (n i)) (n i) (H i) T‖ < H i * L i :=
  bound hH hL hM hY hn hb (tested h hY hR hZ hc hr hz ht)

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalSystem
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}

def d0 : ℝ := 1249/2500
theorem d0_pos : 0<d0 := by norm_num [d0]
theorem d0_small : d0<1/2 := by norm_num [d0]

structure ScaleData (s : Scale ι) (X H Z D : ι → ℕ) : Prop where
  base : ∀ i,s.X i=X i
  range : ∀ᶠ i in s.l,2≤Z i ∧ sizes (X i) (H i)
  length : Count s H (2/3)
  presieve : Count s Z 0
  level : ∀ i,D i=height (X i)

variable (h : ScaleData s X H Z D)
namespace ScaleData
include h

theorem n : Count s X 1 := s.rate.congr (Eventually.of_forall h.base)
theorem grow : Tendsto X s.l atTop := tendsto_natCast_atTop_iff.mp (h.n.rate.grow zero_lt_one)
theorem divisor : Count s D d0 := (height_rate h.n).equiv (Eventually.of_forall fun i => (h.level i).symm)
theorem aux : Count s (fun i => bank (Z i)) 0 := bank_rate h.presieve
theorem fits : ∀ᶠ i in s.l,bank (Z i)*D i≤X i :=
  (h.aux.mul h.divisor).le h.n (by norm_num [d0])
theorem lower : Count s (fun i => (Sw.base (D i)).stop) (d0/4) := by
  have hb := (h.divisor.rate.real (1/4)).adjust (show 1/4*d0=d0/4 by ring)
  exact hb.ceil ((hb.grow (by have := d0_pos;positivity)).eventually_ge_atTop _)
theorem middle : Count s (fun i => pivot (D i)) (2/3*d0) := by
  have hb := h.divisor.rate.real (2/3)
  exact hb.ceil ((hb.grow (by have := d0_pos;positivity)).eventually_ge_atTop _)
theorem regular : ∀ᶠ i in s.l,
    Regular (X i) (H i) 0 (vM (H i)) ∧
    Regular (X i) (H i) 2 (triples (3*X i) (D i) (H i)) := by
  have hz := ((h.n.rate.real eta).pow 8).lt h.lower.rate (by norm_num [eta,d0])
  filter_upwards [h.grow.eventually vm_regular,h.grow.eventually box_regular,h.range,
    (s.c 2).le h.lower (by norm_num [d0]),h.lower.le h.n (by norm_num [d0]),hz]
    with i hv hb hr h₀ h₁ h₂
  exact ⟨hv _ hr.2,hb hr.2 h₀ h₁ h₂.le (fun j => (entry (Sw.base (D i)).stop (pivot (D i)) j:ℝ)) (fun _ => ((3*X i:ℕ):ℝ)+1)⟩

end ScaleData
end Local
end ChenMoving.Tw
end
end
