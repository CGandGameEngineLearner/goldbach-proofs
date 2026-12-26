import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup029
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowExactRawDifference
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowBandUniform
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowPhysicalSlice

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwBand
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

open StepWindowPhysicalSlice StepWindowRawPrimeAssembly StepWindowExactRawDifference
open StepWindowAggregateBand StepWindowRawContinuumAssembly

def primeBox {k : ℕ} (B Z H : ℕ) (l u : Fin k → ℝ) : Weight where
  coeff := fun n => (atProduct (rawNat Z B l u) n).card
  model := fun y => originalCDF Z l u (y+H:ℕ) - originalCDF Z l u y

theorem real_A {k : ℕ} (Z : ℕ) (l u : Fin k → ℝ) (x : ℝ) :
    A Z l u x = (originalCDF Z l u x:ℂ) := by
  unfold A originalCDF
  rw [←integral_complex_ofReal]
  simp [productMeasureIntegrand]

theorem primeBox_delta {k q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {B Z y H : ℕ} (hz : 2≤Z) (hy : 1≤y) (hb : y+H≤B) (l u : Fin (k+1) → ℝ) :
    delta (primeBox B Z H l u) χ y H = extendedCDF k q χ Z B l u (y+H:ℕ) -
      extendedCDF k q χ Z B l u y := by
  induction H with
  | zero =>
    simp [delta,interval,primeBox]
  | succ h ih =>
    have e := extended_delta k q χ Z B (y+h.succ) l u hz (by omega) hb
    rw [real_A,real_A,show ((y+h.succ:ℕ):ℝ)-1=((y+h:ℕ):ℝ) by push_cast;ring] at e
    have hs : interval y h.succ = insert (y+h.succ) (interval y h) := by
      ext n
      simp only [interval,mem_insert,mem_Ioc]
      omega
    have eq := ih (by omega)
    rw [delta,hs,sum_insert (by simp [interval] <;> omega)]
    simp only [delta,primeBox,Complex.ofReal_natCast,Complex.ofReal_sub,Nat.cast_add,Nat.cast_succ] at eq e ⊢
    split_ifs at eq e ⊢ <;> linear_combination eq - e

theorem sum_shift_le {X Y : ℕ} (_h : Y≤X) (f : ℕ → ℝ) (hn : ∀ n,0≤f n) :
    (∑ y∈Ico Y (2*Y),f (y+2)) ≤ ∑ i∈range (Y+2),f (Y+2+i) := by
  have e : Ico Y (2*Y) = (range Y).image (Y+·) := by
    ext n
    simp only [mem_Ico,mem_image,mem_range]
    exact ⟨fun h => ⟨n-Y,by omega,by omega⟩,by rintro ⟨i,hi,rfl⟩;omega⟩
  rw [e,sum_image (fun _ _ _ _ hh => Nat.add_left_cancel hh)]
  exact le_trans (le_of_eq (sum_congr rfl (fun i _ => congrArg f (show Y+i+2=Y+2+i by omega))))
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => hn _))

theorem primeBox_var (hgrh : StepWindowPrimeBlock.GRH) (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {X H Y q Z : ℕ} [NeZero q], sizes X H → X≤2*Y → Y≤X → q≤X →
      2≤Z → Z≤X → ∀ (l u : Fin (k+1) → ℝ) (χ : DirichletCharacter ℂ q),
      (∑ y∈Ico Y (2*Y),‖delta (primeBox (3*X) Z H l u) χ (y+2) H‖^2) ≤
        C*X*(1+Real.log (6*(X:ℝ)))^(8*(k+1))*
          ((H:ℝ)+if χ=1 then (H:ℝ)^2/Z else 0) := by
  obtain ⟨C,hC,h⟩ := StepWindowBandUniform.band_uniform hgrh k
  refine ⟨3*C,by positivity,?_⟩
  intro X H Y q Z _ hs hy hy' hq hz hz' l u χ
  have hh := hs.1
  have h' := hs.2.1
  have hw := h q χ (3*X:ℕ) Z l u (Y+2) H (by exact_mod_cast (by omega : 2≤3*X))
    (by exact_mod_cast hz) (Nat.cast_le.mpr (by omega)) (Nat.cast_le.mpr (by omega))
    (by omega) hh (by omega) (by exact_mod_cast (by omega : 3*X≤64*(Y+2)))
    (by exact_mod_cast (by omega : Y+2≤2*(3*X)))
  let F := extendedCDF k q χ Z (3*X:ℕ) l u
  apply le_trans (b:=∑ y∈Ico Y (2*Y),‖F (y+2+H:ℕ) - F (y+2:ℕ)‖^2)
  · apply sum_le_sum
    intro y hy
    obtain ⟨_,h₁⟩ := mem_Ico.mp hy
    rw [primeBox_delta χ hz (by omega) (by omega)]
  · apply (sum_shift_le hy' (fun x => ‖F (x+H:ℕ) - F x‖^2) (fun _ => sq_nonneg _)).trans
    apply hw.trans_eq
    rw [Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*(3*X)=6*X by ring,show C*(3*X)=3*C*X by ring]

end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwSlice
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

theorem product_floor {A B x y z t : ℝ} (ha : 0<A) (hb : A≤B)
    (hx : A≤x) (hy : B≤y) (hz : B≤z) (ht : B≤t) :
    A*B^2*((x+y+z+t)-A-2*B) ≤ x*y*z*t := by
  have hb' := ha.trans_le hb
  have h₁ := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)
  have h₂ := mul_nonneg (sub_nonneg.mpr ht) (show 0≤y+z-2*B by linarith only [hy,hz])
  have h₃ := mul_nonneg (sub_nonneg.mpr hx)
    (show 0≤y+z+t-2*B-A by linarith only [hy,hz,ht,hb])
  have hx' := ha.trans_le hx
  have ht' := hb'.trans_le ht
  linarith only [mul_nonneg (by positivity : 0≤x*t) h₁,
    mul_nonneg (by positivity : 0≤x*B) h₂,
    mul_nonneg (sq_nonneg B) h₃]

def den (L : ℝ) : ℝ := (82/1000*L)*(229/1000*L)^2*(459/1000*L)

theorem box_cost {L : ℝ} (hL : 0<L) :
    (den L)⁻¹ * (231/1000 * L)^3 / ((3:ℕ).factorial:ℝ) ≤ 12*(9/100)/L := by
  norm_num [den,Nat.factorial]
  field_simp
  norm_num

theorem profile_cap {L s : ℝ} (hL : 0<L) (hs : 999/1000*L ≤ s) (hs' : s ≤ L)
    (I : Fin 4 → Set ℝ) (ha : ∀ x∈I 0, 82/1000*L ≤ x)
    (hb : ∀ i, i≠0 → ∀ x∈I i, 229/1000*L ≤ x) :
    StepWindowPhysicalSlice.profile 3 I s ≤ 12*(9/100)/L := by
  let A := 82/1000*L
  let B := 229/1000*L
  have hA : 0<A := by unfold A; positivity
  have hB : A≤B := by unfold A B; linarith only [hL]
  have hB' := hA.trans_le hB
  have hd : 0<den L := by unfold den; positivity
  unfold StepWindowPhysicalSlice.profile
  apply le_trans _ (box_cost hL)
  apply simplex_cap ![A,B,B] (by positivity) (by positivity)
  intro x h
  let t := s - (x 0 + x 1 + x 2)
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Finset.prod_empty, Fin.succ_zero_eq_one,Fin.succ_one_eq_two,add_zero,
    mul_one,←add_assoc] at h ⊢
  have he : Fin.last 3 = (3:Fin 4) := by decide
  have h₀ : (0:Fin 3).castSucc = 0 := by decide
  have h₁ : (1:Fin 3).castSucc = 1 := by decide
  have h₂ : (2:Fin 3).castSucc = 2 := by decide
  simp only [he,h₀,h₁,h₂] at h ⊢
  have hx : x 0 ∈ I 0 := by by_contra hn; simp [hn] at h
  have hy : x 1 ∈ I 1 := by by_contra hn; simp [hn] at h
  have hz : x 2 ∈ I 2 := by by_contra hn; simp [hn] at h
  have ht : t ∈ I 3 := by by_contra hn; unfold t at hn; simp [hn] at h
  have hx' : A≤x 0 := ha _ hx
  have hy' : B≤x 1 := hb 1 (by decide) _ hy
  have hz' : B≤x 2 := hb 2 (by decide) _ hz
  have ht' : B≤t := hb 3 (by decide) _ ht
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> first | exact hx' | exact hy' | exact hz'
  · change x 0-A+(x 1-B)+(x 2-B) ≤ _
    unfold t B at ht'
    unfold A B
    linarith only [hs',ht']
  · have hprod : den L ≤ x 0*x 1*x 2*t := by
      apply le_trans _ (product_floor hA hB hx' hy' hz' ht')
      exact mul_le_mul_of_nonneg_left
        (by unfold t A B; linarith only [hs] : 459/1000 * L ≤ x 0+x 1+x 2+t-A-2*B)
        (by positivity)
    unfold t at ht
    simp only [ite_eq_left ht,ite_eq_left hx,ite_eq_left hy,ite_eq_left hz]
    apply le_trans _ (one_div_le_one_div_of_le hd hprod |>.trans_eq (one_div _))
    exact le_of_eq (by unfold t; simp only [one_div,mul_inv];ring)

end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwMeasure
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

open MeasureTheory StepWindowPhysicalSlice

def edge (a b : ℕ) (i : Fin 4) := if i=0 then a else b

def productWeight (B a b H : ℕ) :=
  primeBox B a H (fun i => (edge a b i:ℝ)) (fun _ => (B:ℝ)+1)

theorem integrable_bound {s t M : ℝ} (hs : s≤t) (hM : 0≤M)
    (f : ℝ → ℝ) (h : ∀ x∈Set.Ioc s t, 0≤f x ∧ f x≤M) :
    0≤(∫ x in Set.Ioc s t,f x) ∧ (∫ x in Set.Ioc s t,f x)≤M*(t-s) := by
  constructor
  · exact setIntegral_nonneg measurableSet_Ioc (fun x hx => (h x hx).1)
  by_cases hi : IntegrableOn f (Set.Ioc s t)
  · apply (setIntegral_mono_on hi (show IntegrableOn (fun _ => M) (Set.Ioc s t) volume from integrableOn_const (by simp))
      measurableSet_Ioc (fun x hx => (h x hx).2)).trans_eq
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hs,smul_eq_mul,mul_comm]
  · rw [integral_undef hi]
    exact mul_nonneg hM (sub_nonneg.mpr hs)

theorem product_model {B a b H y : ℕ} (ha : 2≤a) (hab : a≤b) (hB : 16≤B)
    (hy : 0<y) (hY : y+H≤B) (hL : 999/1000*Real.log B ≤ Real.log y)
    (hA : 82/1000*Real.log B ≤ Real.log a) (hB' : 229/1000*Real.log B ≤ Real.log b) :
    0≤(productWeight B a b H).model y ∧
      (productWeight B a b H).model y ≤ 12*(9/100)/Real.log B * H := by
  let U := Real.log ((B:ℝ)+1)
  let I (i : Fin 4) := Set.Ico (Real.log (edge a b i)) U
  have h₀ : (0:ℝ)<y := Nat.cast_pos.mpr hy
  have ht : 0<Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1<B))
  have hl : Real.log 2 < U := Real.log_lt_log (by norm_num)
    (by exact_mod_cast (by omega : 2<B+1))
  have he (i) : (2:ℝ)≤edge a b i := by
    exact_mod_cast (show 2≤edge a b i by unfold edge;split <;> omega)
  have hv (i) (x : ℝ) : (a:ℝ)≤x ∧ x ∈ Set.Ico (edge a b i:ℝ) ((B:ℝ)+1) ↔
      0<x ∧ Real.log x ∈ I i := by
    have hpos : (0:ℝ)<edge a b i := by linarith only [he i]
    have hea : (a:ℝ)≤edge a b i := Nat.cast_le.mpr (by unfold edge;split <;> omega)
    constructor
    · rintro ⟨_,h₁,h₂⟩
      exact ⟨hpos.trans_le h₁,Real.log_le_log hpos h₁,Real.log_lt_log (hpos.trans_le h₁) h₂⟩
    · rintro ⟨hx,h₁,h₂⟩
      have h₃ := (Real.log_le_log_iff hpos hx).mp h₁
      exact ⟨hea.trans h₃,h₃,(Real.log_lt_log_iff hx (by positivity)).mp h₂⟩
  have hI : ∀ i,MeasurableSet (I i) ∧ I i ⊆ Set.Icc (Real.log 2) U :=
    fun i => ⟨measurableSet_Ico,fun _ h => ⟨(Real.log_le_log (by norm_num) (he i)).trans h.1,h.2.le⟩⟩
  have hle : (y:ℝ)≤(y+H:ℕ) := Nat.cast_le.mpr (by omega)
  have hp := volume_profile 3 a (fun i => (edge a b i:ℝ)) (fun _ => (B:ℝ)+1) I U
    (by exact_mod_cast ha) hl hI hv _ _ h₀ hle
  change 0 ≤ originalCDF _ _ _ _ - originalCDF _ _ _ _ ∧
    originalCDF _ _ _ _ - originalCDF _ _ _ _ ≤ _
  rw [hp]
  have hd : (H:ℝ)=((y+H:ℕ):ℝ)-y := by push_cast;ring
  nth_rw 1 [hd]
  apply integrable_bound hle (by positivity)
  intro x hx
  constructor
  · unfold StepWindowPhysicalSlice.profile
    apply integral_nonneg
    intro p
    have hval (J : Set ℝ) (hj : J ⊆ Set.Icc (Real.log 2) U) (s : ℝ) : 0 ≤ if s∈J then s⁻¹ else 0 := by
      split
      · next h => exact inv_nonneg.mpr ((Real.log_pos (by norm_num : (1:ℝ)<2)).le.trans (hj h).1)
      · exact le_rfl
    exact mul_nonneg (hval _ (hI (Fin.last 3)).2 (Real.log x-∑ i,p i)) (prod_nonneg fun i _ => hval _ (hI i.castSucc).2 (p i))
  apply profile_cap ht (hL.trans (Real.log_le_log h₀ hx.1.le))
    (Real.log_le_log (h₀.trans hx.1) (hx.2.trans (Nat.cast_le.mpr hY)))
  · intro t htt
    exact hA.trans (by simpa [edge] using htt.1)
  · intro i hi t htt
    exact hB'.trans (by simpa [edge,hi] using htt.1)

end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwLog
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

open MeasureTheory

theorem hi_log : Real.log ((334:ℝ)/1000 / (1248/10000)) ≤ 985/1000 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)< ((334:ℝ)/1000 / (1248/10000))*3/2^3)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by norm_num),
    Real.log_pow,Nat.cast_ofNat] at hh
  linarith only [hh,Real.log_three_gt_d9,Real.log_two_lt_d9]

theorem lo_log : 488/1000 ≤ Real.log (((666:ℝ)/1000 - 1248/10000)/(666/1000-334/1000)) := by
  let r : ℝ := ((666:ℝ)/1000 - 1248/10000)/(666/1000-334/1000)
  have hr : 0<r := by unfold r;norm_num
  have hh := Real.log_le_sub_one_of_pos (by positivity : 0<(3:ℝ)^3/2^4/r)
  rw [Real.log_div (by positivity) hr.ne',Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hh
  unfold r at hh
  linarith only [hh,Real.log_three_gt_d9,Real.log_two_lt_d9]

def divCost (B C E x : ℝ) := (C-x) / (x*B*(E-x))

theorem cost_split {B C E x : ℝ} (hb : 0<B) (hx : 0<x) (he : x<E) :
    divCost B C E x = ((C/E)*x⁻¹ - (1-C/E)*(E-x)⁻¹) / B := by
  have he' := hx.trans he
  have hd := sub_pos.mpr he
  unfold divCost
  field_simp
  ring

theorem cost_integrable {A B C E : ℝ} (ha : 0<A) (hb : 0<B) (hc : C<E) :
    IntegrableOn (divCost B C E) (Set.Icc A C) := by
  apply ContinuousOn.integrableOn_Icc
  apply ContinuousOn.div (show ContinuousOn (fun x => C-x) (Set.Icc A C) by fun_prop)
    (show ContinuousOn (fun x => x*B*(E-x)) (Set.Icc A C) by fun_prop)
  intro x hx
  exact (mul_pos (mul_pos (ha.trans_le hx.1) hb) (sub_pos.mpr (hx.2.trans_lt hc))).ne'

theorem price_integral {A B C E : ℝ} (ha : 0<A) (hab : A≤C) (hb : 0<B) (hc : C<E) :
    (∫ x in Set.Icc A C, divCost B C E x) =
      ((C/E)*Real.log (C/A) - (1-C/E)*Real.log ((E-A)/(E-C))) / B := by
  have hm : IntegrableOn (fun x => x⁻¹) (Set.Icc A C) := by
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_id.inv₀ fun x h => (ha.trans_le h.1).ne'
  have hn : IntegrableOn (fun x => (E-x)⁻¹) (Set.Icc A C) := by
    apply ContinuousOn.integrableOn_Icc
    exact (show ContinuousOn (fun x => E-x) _ by fun_prop).inv₀ fun x h => (sub_pos.mpr (h.2.trans_lt hc)).ne'
  rw [setIntegral_congr_fun measurableSet_Icc (g:=fun x => ((C/E)*x⁻¹ - (1-C/E)*(E-x)⁻¹)/B)
    (fun _ hx => cost_split hb (ha.trans_le hx.1) (hx.2.trans_lt hc))]
  rw [integral_div,integral_sub (hm.const_mul _) (hn.const_mul _),
    integral_const_mul,integral_const_mul,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le hab,←intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹),
    integral_inv_of_pos ha (ha.trans_le hab),
    integral_inv_of_pos (sub_pos.mpr hc) (sub_pos.mpr (hab.trans_lt hc))]
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwSlice
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

open MeasureTheory

theorem price_bound {L : ℝ} (hl : 0<L) :
    (∫ x in Set.Icc (1248/10000*L) (334/1000*L), divCost (333/1000*L)
      (334/1000*L) (666/1000*L) x) ≤ 4*(1885/10000)/L := by
  rw [price_integral (by positivity) (by linarith only [hl]) (by positivity) (by linarith only [hl])]
  rw [show 666/1000*L-1248/10000*L=(666/1000-1248/10000)*L by ring,
    show 666/1000*L-334/1000*L=(666/1000-334/1000)*L by ring]
  simp only [mul_div_mul_right _ _ hl.ne']
  rw [div_le_div_iff₀ (by positivity) hl]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hl.le
  linarith only [hi_log,lo_log]

theorem triangle_bound {A B C E : ℝ} (ha : 0<A) (hab : A≤C) (hb : 0<B) (hc : C<E)
    (f : (Fin 2 → ℝ) → ℝ) (h : ∀ p,f p≠0 → A≤p 0 ∧ B≤p 1 ∧ p 1-B≤C-p 0 ∧
      f p ≤ (p 0*B*(E-p 0))⁻¹) :
    (∫ p,f p) ≤ ∫ x in Set.Icc A C,divCost B C E x := by
  let F := fun p : ℝ × (Fin 1 → ℝ) => f (Fin.cons p.1 p.2)
  have hi : (∫ x, f x) = ∫ p, F p ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [←(volume_preserving_piFinSuccAbove (fun _ : Fin (1+1) => ℝ) 0).symm.integral_comp']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
      Equiv.coe_fn_mk,Fin.zero_succAbove,F]
    rfl
  rw [hi]
  by_cases hint : Integrable F (MeasureTheory.volume.prod MeasureTheory.volume)
  · rw [integral_prod F hint]
    have spec (t : ℝ) (x : Fin 1 → ℝ) (hh : F (t,x)≠0) :
        t∈Set.Icc A C ∧ B≤x 0 ∧ x 0-B≤C-t ∧ F (t,x) ≤ (t*B*(E-t))⁻¹ := by
      have he := h (Fin.cons t x) hh
      have h₁ : (1:Fin 2) = Fin.succ 0 := rfl
      simp only [h₁,Fin.cons_succ,Fin.cons_zero] at he
      exact ⟨⟨he.1,by linarith only [he.2.1,he.2.2.1]⟩,he.2⟩
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Icc A C) (fun t ht => by
      have hx : (fun x => F (t,x)) = fun _ => 0 :=
        funext fun x => not_not.mp (fun hh => ht (spec t x hh).1)
      rw [hx,integral_zero])]
    apply setIntegral_mono_on hint.integral_prod_left.integrableOn
      (cost_integrable ha hb hc) measurableSet_Icc
    intro t ht
    have hh := ha.trans_le ht.1
    have he := sub_pos.mpr (ht.2.trans_lt hc)
    apply le_trans (simplex_cap (fun _ : Fin 1 => B) (sub_nonneg.mpr ht.2)
      (by positivity : 0≤(t*B*(E-t))⁻¹) (fun x => F (t,x)) ?_)
    · exact le_of_eq (by simp [divCost,div_eq_mul_inv,mul_comm])
    intro p hp
    obtain ⟨_,h₁,h₂,h₃⟩ := spec _ _ hp
    exact ⟨fun i => by rw [Subsingleton.elim i 0];exact h₁,by simpa using h₂,h₃⟩
  rw [integral_undef hint]
  apply setIntegral_nonneg measurableSet_Icc
  intro t ht
  exact div_nonneg (sub_nonneg.mpr ht.2)
    (mul_nonneg (mul_nonneg (ha.le.trans ht.1) hb.le) (sub_nonneg.mpr (ht.2.trans hc.le)))
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwProfile
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

theorem triple_profile {L s : ℝ} (hL : 0<L) (hs : 999/1000*L ≤ s) (hs' : s ≤ L)
    (I : Fin 3 → Set ℝ) (ha : ∀ x∈I 0, 1248/10000*L ≤ x)
    (hb : ∀ i, i≠0 → ∀ x∈I i, 333/1000*L ≤ x) :
    StepWindowPhysicalSlice.profile 2 I s ≤ 4*(1885/10000)/L := by
  let A := 1248/10000*L
  let B := 333/1000*L
  let C := 334/1000*L
  let E := 666/1000*L
  have hA : 0<A := by unfold A; positivity
  have hB : 0<B := by unfold B; positivity
  have hC : A≤C := by unfold A C;linarith only [hL]
  have hE : C<E := by unfold C E;linarith only [hL]
  unfold StepWindowPhysicalSlice.profile
  apply le_trans _ (price_bound hL)
  apply triangle_bound hA hC hB hE
  intro x h
  let t := s - (x 0 + x 1)
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Finset.prod_empty, Fin.succ_zero_eq_one,add_zero,mul_one] at h ⊢
  have he : Fin.last 2 = (2:Fin 3) := by decide
  have h₀ : (0:Fin 2).castSucc = 0 := by decide
  have h₁ : (1:Fin 2).castSucc = 1 := by decide
  simp only [he,h₀,h₁] at h ⊢
  have hx : x 0 ∈ I 0 := by by_contra hn; simp [hn] at h
  have hy : x 1 ∈ I 1 := by by_contra hn; simp [hn] at h
  have ht : t ∈ I 2 := by by_contra hn; unfold t at hn; simp [hn] at h
  have hx' : A≤x 0 := ha _ hx
  have hy' : B≤x 1 := hb 1 (by decide) _ hy
  have ht' : B≤t := hb 2 (by decide) _ ht
  have hh : x 1-B≤C-x 0 := by unfold t B at ht'; unfold B C; linarith only [ht',hs']
  refine ⟨hx',hy',hh,?_⟩
  have hh' : x 0≤C := by linarith only [hh,hy']
  have hp := hA.trans_le hx'
  have hd : 0<x 0*B*(E-x 0) := mul_pos (mul_pos hp hB) (sub_pos.mpr (hh'.trans_lt hE))
  have hm : x 0*B*(E-x 0) ≤ x 0*x 1*t := by
    have h₁ : E-x 0 ≤ x 1+t-B := by unfold E t B;linarith only [hs]
    have h₂ : B*(E-x 0) ≤ x 1*t := by
      linarith only [mul_le_mul_of_nonneg_left h₁ hB.le,
        mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr ht')]
    rw [mul_assoc (x 0) B,mul_assoc (x 0) (x 1)]
    exact mul_le_mul_of_nonneg_left h₂ hp.le
  unfold t at ht
  simp only [ite_eq_left ht,ite_eq_left hx,ite_eq_left hy]
  apply le_trans _ (one_div_le_one_div_of_le hd hm |>.trans_eq (one_div _))
  exact le_of_eq (by unfold t; simp only [one_div,mul_inv];ring)
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwMeasure
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

open MeasureTheory StepWindowPhysicalSlice

def entry (a b : ℕ) (i : Fin 3) := if i=0 then a else b

def tripleWeight (B a b H : ℕ) :=
  primeBox B a H (fun i => (entry a b i:ℝ)) (fun _ => (B:ℝ)+1)

theorem triple_model {B a b H y : ℕ} (ha : 2≤a) (hab : a≤b) (hB : 16≤B)
    (hy : 0<y) (hY : y+H≤B) (hL : 999/1000*Real.log B ≤ Real.log y)
    (hA : 1248/10000*Real.log B ≤ Real.log a) (hB' : 333/1000*Real.log B ≤ Real.log b) :
    0≤(tripleWeight B a b H).model y ∧
      (tripleWeight B a b H).model y ≤ 4*(1885/10000)/Real.log B * H := by
  let U := Real.log ((B:ℝ)+1)
  let I (i : Fin 3) := Set.Ico (Real.log (entry a b i)) U
  have h₀ : (0:ℝ)<y := Nat.cast_pos.mpr hy
  have ht : 0<Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1<B))
  have hl : Real.log 2 < U := Real.log_lt_log (by norm_num)
    (by exact_mod_cast (by omega : 2<B+1))
  have he (i) : (2:ℝ)≤entry a b i := by
    exact_mod_cast (show 2≤entry a b i by unfold entry;split <;> omega)
  have hv (i) (x : ℝ) : (a:ℝ)≤x ∧ x ∈ Set.Ico (entry a b i:ℝ) ((B:ℝ)+1) ↔
      0<x ∧ Real.log x ∈ I i := by
    have hpos : (0:ℝ)<entry a b i := by linarith only [he i]
    have hea : (a:ℝ)≤entry a b i := Nat.cast_le.mpr (by unfold entry;split <;> omega)
    constructor
    · rintro ⟨_,h₁,h₂⟩
      exact ⟨hpos.trans_le h₁,Real.log_le_log hpos h₁,Real.log_lt_log (hpos.trans_le h₁) h₂⟩
    · rintro ⟨hx,h₁,h₂⟩
      have h₃ := (Real.log_le_log_iff hpos hx).mp h₁
      exact ⟨hea.trans h₃,h₃,(Real.log_lt_log_iff hx (by positivity)).mp h₂⟩
  have hI : ∀ i,MeasurableSet (I i) ∧ I i ⊆ Set.Icc (Real.log 2) U :=
    fun i => ⟨measurableSet_Ico,fun _ h => ⟨(Real.log_le_log (by norm_num) (he i)).trans h.1,h.2.le⟩⟩
  have hle : (y:ℝ)≤(y+H:ℕ) := Nat.cast_le.mpr (by omega)
  have hp := volume_profile 2 a (fun i => (entry a b i:ℝ)) (fun _ => (B:ℝ)+1) I U
    (by exact_mod_cast ha) hl hI hv _ _ h₀ hle
  change 0 ≤ originalCDF _ _ _ _ - originalCDF _ _ _ _ ∧
    originalCDF _ _ _ _ - originalCDF _ _ _ _ ≤ _
  rw [hp]
  have hd : (H:ℝ)=((y+H:ℕ):ℝ)-y := by push_cast;ring
  nth_rw 1 [hd]
  apply integrable_bound hle (by positivity)
  intro x hx
  constructor
  · unfold StepWindowPhysicalSlice.profile
    apply integral_nonneg
    intro p
    have hval (J : Set ℝ) (hj : J ⊆ Set.Icc (Real.log 2) U) (s : ℝ) : 0 ≤ if s∈J then s⁻¹ else 0 := by
      split
      · next h => exact inv_nonneg.mpr ((Real.log_pos (by norm_num : (1:ℝ)<2)).le.trans (hj h).1)
      · exact le_rfl
    exact mul_nonneg (hval _ (hI (Fin.last 2)).2 (Real.log x-∑ i,p i)) (prod_nonneg fun i _ => hval _ (hI i.castSucc).2 (p i))
  apply triple_profile ht (hL.trans (Real.log_le_log h₀ hx.1.le))
    (Real.log_le_log (h₀.trans hx.1) (hx.2.trans (Nat.cast_le.mpr hY)))
  · intro t htt
    exact hA.trans (by simpa [entry] using htt.1)
  · intro i hi t htt
    exact hB'.trans (by simpa [entry,hi] using htt.1)

end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwPack
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

open StepWindowRawPrimeAssembly

theorem pack {B a b m : ℕ} (H : ℕ) (hab : a≤b) (hm : m≤B)
    {k : ℕ} (f : Equiv.Perm (Fin k) → Fin 4 → ℕ) (hf : Function.Injective f)
    (h : ∀ σ, (∏ i, f σ i) = m ∧ ∀ i, f σ i∈m.primeFactors ∧ edge a b i≤f σ i) :
    (k.factorial:ℝ) ≤ (productWeight B a b H).coeff m := by
  change (k.factorial:ℝ) ≤ ((atProduct (rawNat a B (fun i => (edge a b i:ℝ))
    (fun _ => (B:ℝ)+1)) m).card:ℝ)
  apply Nat.cast_le.mpr
  have hk : k.factorial=(univ : Finset (Equiv.Perm (Fin k))).card := by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [hk]
  apply card_le_card_of_injOn f _ hf.injOn
  intro σ _
  apply mem_filter.mpr
  refine ⟨rawNat_mem.mpr ?_,(h σ).1⟩
  intro i
  obtain ⟨he,hl⟩ := (h σ).2 i
  obtain ⟨hp,hd,h₀⟩ := Nat.mem_primeFactors.mp he
  have hB := (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hd).trans hm
  have ha : a≤edge a b i := by unfold edge;split <;> omega
  exact ⟨hp,ha.trans hl,hB,Nat.cast_le.mpr hl,by exact_mod_cast (show f σ i<B+1 by omega)⟩

def permute {S : Finset ℕ} {k : ℕ} (hc : S.card=k) (σ : Equiv.Perm (Fin k)) (i : Fin k) :=
  ((Fintype.equivFinOfCardEq (show Fintype.card S=k by simp [hc])).symm (σ i) : S).val

theorem perm_mem {S : Finset ℕ} {k : ℕ} (hc : S.card=k) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    permute hc σ i ∈ S := Subtype.property _

theorem perm_prod {S : Finset ℕ} {k : ℕ} (hc : S.card=k) (σ : Equiv.Perm (Fin k)) :
    (∏ i,permute hc σ i) = ∏ p ∈ S,p := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S=k by simp [hc])).symm
  exact ((σ.trans e).prod_comp (fun p => p.val)).trans (prod_coe_sort S (fun p => p))

theorem perm_inj {S : Finset ℕ} {k : ℕ} (hc : S.card=k) : Function.Injective (permute hc) := by
  intro σ τ h
  apply Equiv.ext; intro i
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S=k by simp [hc])).symm
  exact e.injective (Subtype.ext (congrFun h i))

theorem pack_all {B a b m : ℕ} (H : ℕ) (hab : a≤b) (hm : m≤B) (hs : Squarefree m)
    (hc : m.primeFactors.card=4) (h : ∀ p∈m.primeFactors, b≤p) :
    24 ≤ (productWeight B a b H).coeff m := by
  rw [show (24:ℝ)=((4:ℕ).factorial:ℝ) by norm_num [Nat.factorial]]
  apply pack H hab hm (permute hc) (perm_inj hc)
  intro σ
  refine ⟨(perm_prod hc σ).trans (Nat.prod_primeFactors_of_squarefree hs),fun i =>
    ⟨perm_mem hc σ i, le_trans ?_ (h _ (perm_mem hc σ i))⟩⟩
  unfold edge;split <;> omega

theorem pack_at {B a b m p : ℕ} (H : ℕ) (hab : a≤b) (hm : m≤B) (hs : Squarefree m)
    (hp : p∈m.primeFactors) (ha : a≤p) (hc : (m.primeFactors.erase p).card=3)
    (h : ∀ q∈m.primeFactors.erase p, b≤q) :
    6 ≤ (productWeight B a b H).coeff m := by
  rw [show (6:ℝ)=((3:ℕ).factorial:ℝ) by norm_num [Nat.factorial]]
  let f : Equiv.Perm (Fin 3) → Fin 4 → ℕ := fun σ => Fin.cons p (permute hc σ)
  apply pack H hab hm f
  · intro σ τ he
    apply perm_inj hc
    funext i
    simpa [f] using congrFun he i.succ
  intro σ
  constructor
  · rw [Fin.prod_univ_succ]
    simp only [f,Fin.cons_zero,Fin.cons_succ,perm_prod hc σ]
    exact (mul_prod_erase _ (fun q => q) hp).trans (Nat.prod_primeFactors_of_squarefree hs)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [f,edge] using (And.intro hp ha)
  · simp only [f,Fin.cons_succ,edge,Fin.succ_ne_zero,ite_false]
    exact ⟨(mem_erase.mp (perm_mem hc σ j)).2,h _ (perm_mem hc σ j)⟩
end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwPack
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

open StepWindowRawPrimeAssembly

theorem place {B a b m : ℕ} (H : ℕ) (hab : a≤b) (hm : m≤B)
    {k : ℕ} (f : Equiv.Perm (Fin k) → Fin 3 → ℕ) (hf : Function.Injective f)
    (h : ∀ σ, (∏ i, f σ i) = m ∧ ∀ i, f σ i∈m.primeFactors ∧ entry a b i≤f σ i) :
    (k.factorial:ℝ) ≤ (tripleWeight B a b H).coeff m := by
  change (k.factorial:ℝ) ≤ ((atProduct (rawNat a B (fun i => (entry a b i:ℝ))
    (fun _ => (B:ℝ)+1)) m).card:ℝ)
  apply Nat.cast_le.mpr
  have hk : k.factorial=(univ : Finset (Equiv.Perm (Fin k))).card := by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [hk]
  apply card_le_card_of_injOn f _ hf.injOn
  intro σ _
  apply mem_filter.mpr
  refine ⟨rawNat_mem.mpr ?_,(h σ).1⟩
  intro i
  obtain ⟨he,hl⟩ := (h σ).2 i
  obtain ⟨hp,hd,h₀⟩ := Nat.mem_primeFactors.mp he
  have hB := (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hd).trans hm
  have ha : a≤entry a b i := by unfold entry;split <;> omega
  exact ⟨hp,ha.trans hl,hB,Nat.cast_le.mpr hl,by exact_mod_cast (show f σ i<B+1 by omega)⟩

theorem three_all {B a b m : ℕ} (H : ℕ) (hab : a≤b) (hm : m≤B) (hs : Squarefree m)
    (hc : m.primeFactors.card=3) (h : ∀ p∈m.primeFactors, b≤p) :
    6 ≤ (tripleWeight B a b H).coeff m := by
  rw [show (6:ℝ)=((3:ℕ).factorial:ℝ) by norm_num [Nat.factorial]]
  apply place H hab hm (permute hc) (perm_inj hc)
  intro σ
  refine ⟨(perm_prod hc σ).trans (Nat.prod_primeFactors_of_squarefree hs),fun i =>
    ⟨perm_mem hc σ i, le_trans ?_ (h _ (perm_mem hc σ i))⟩⟩
  unfold entry;split <;> omega

theorem three_at {B a b m p : ℕ} (H : ℕ) (hab : a≤b) (hm : m≤B) (hs : Squarefree m)
    (hp : p∈m.primeFactors) (ha : a≤p) (hc : (m.primeFactors.erase p).card=2)
    (h : ∀ q∈m.primeFactors.erase p, b≤q) :
    2 ≤ (tripleWeight B a b H).coeff m := by
  rw [show (2:ℝ)=((2:ℕ).factorial:ℝ) by norm_num [Nat.factorial]]
  let f : Equiv.Perm (Fin 2) → Fin 3 → ℕ := fun σ => Fin.cons p (permute hc σ)
  apply place H hab hm f
  · intro σ τ he
    apply perm_inj hc
    funext i
    simpa [f] using congrFun he i.succ
  intro σ
  constructor
  · rw [Fin.prod_univ_succ]
    simp only [f,Fin.cons_zero,Fin.cons_succ,perm_prod hc σ]
    exact (mul_prod_erase _ (fun q => q) hp).trans (Nat.prod_primeFactors_of_squarefree hs)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [f,entry] using (And.intro hp ha)
  · simp only [f,Fin.cons_succ,entry,Fin.succ_ne_zero,ite_false]
    exact ⟨(mem_erase.mp (perm_mem hc σ j)).2,h _ (perm_mem hc σ j)⟩

end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwTriple
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

theorem triple_nonneg (B a b H m : ℕ) : 0≤(tripleWeight B a b H).coeff m :=
  Nat.cast_nonneg _

theorem three_size {m a b p : ℕ} (hs : Squarefree m) (hp : p∈m.primeFactors) (ha : a≤p)
    (hb : 1≤b) (h : ∀ q∈m.primeFactors.erase p,b≤q) (hm : m<a*b^3)
    (hl : 2< m.primeFactorsList.length) :
    m.primeFactors.card=3 ∧ (m.primeFactors.erase p).card=2 := by
  have ht : b^(m.primeFactors.erase p).card ≤ ∏ q ∈ m.primeFactors.erase p,q := by
    rw [←prod_const]
    exact Finset.prod_le_prod h
  have he : m.primeFactors.card = m.primeFactorsList.length :=
    List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  have hc : (m.primeFactors.erase p).card<3 := by
    by_contra! hc
    apply hm.not_ge
    calc
      _ ≤ p * ∏ q∈m.primeFactors.erase p,q :=
        Nat.mul_le_mul ha ((Nat.pow_le_pow_right hb hc).trans ht)
      _ = m := (mul_prod_erase _ (fun q => q) hp).trans (Nat.prod_primeFactors_of_squarefree hs)
  have := card_erase_of_mem hp
  omega

theorem three_cost {M : Finset ℕ} {m B a b : ℕ} (H : ℕ) (hs : Squarefree m)
    (hab : a≤b) (hb : 1≤b) (hB : m≤B) (hm : m<a*b^3) (hl : 2< m.primeFactorsList.length)
    (h : ∀ p∈m.primeFactors, a≤p ∧ (p<b → p∈M)) :
    max (1 - 1/2*(M.card:ℝ)) 0 ≤ (tripleWeight B a b H).coeff m / 4 := by
  have h₀ := triple_nonneg B a b H m
  apply max_le _ (by positivity)
  by_cases hc : 2≤M.card
  · have hh : (2:ℝ)≤M.card := by exact_mod_cast hc
    linarith only [h₀,hh]
  have he : m.primeFactors.Nonempty :=
    card_pos.mp (by rw [show m.primeFactors.card = m.primeFactorsList.length from
      List.toFinset_card_of_nodup hs.nodup_primeFactorsList];omega)
  let p := m.primeFactors.min' he
  have hp : p∈m.primeFactors := min'_mem _ _
  have ha := (h p hp).1
  have hq (q) (hq : q∈m.primeFactors.erase p) : b≤q := by
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    by_contra! hlt
    have hsub : ({q,p}:Finset ℕ) ⊆ M := by
      intro i hi
      rcases mem_insert.mp hi with h₁|h₁
      · rw [h₁]; exact (h q hq).2 hlt
      rw [mem_singleton.mp h₁]
      exact (h p hp).2 ((min'_le _ q hq).trans_lt hlt)
    have ht := card_le_card hsub
    simp [hne] at ht
    omega
  obtain ⟨h₁,h₂⟩ := three_size hs hp ha hb hq hm hl
  by_cases hx : p<b
  · have hh : (1:ℝ)≤M.card := by exact_mod_cast (card_pos.mpr (show M.Nonempty from ⟨p,(h p hp).2 hx⟩))
    linarith only [hh,three_at H hab hB hs hp ha h₂ hq]
  have hbig : ∀ q∈m.primeFactors,b≤q := fun q hh => (le_of_not_gt hx).trans (min'_le _ q hh)
  linarith only [Nat.cast_nonneg (α:=ℝ) M.card,three_all H hab hB hs h₁ hbig]

end ChenMoving.Tw
end
end
