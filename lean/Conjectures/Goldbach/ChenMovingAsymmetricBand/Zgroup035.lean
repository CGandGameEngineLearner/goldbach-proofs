import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup034
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup033
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup019
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup011
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup014

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwL1
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

theorem basic_l1 {H X Z : ℕ} {T : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {v : Weight} (s : Finset ℕ) (hx : s.card≤X) (hz : T^8≤Z) (ht : 0<T)
    (h : (∑ y∈s,‖delta v χ y H‖^2) ≤ X*T^2*((H:ℝ)+(@ite ℝ (χ=1) (FunLike.toDecidableEq χ 1) ((H:ℝ)^2/Z) 0))) :
    (∑ y∈s,‖delta v χ y H‖) ≤ X*(T*Real.sqrt H)+(@ite ℝ (χ=1) (FunLike.toDecidableEq χ 1) ((X:ℝ)*(H/T^3)) 0) := by
  split_ifs at h ⊢
  · rw [←mul_add]
    refine l1_l2 _ hx (by positivity) (by positivity) (h.trans ?_)
    rw [mul_assoc,mul_add,mul_pow,Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg (H:ℝ)) (by positivity) hz)
        (sq_nonneg T)) (by field_simp;ring_nf;exact le_rfl))) (Nat.cast_nonneg X)
  · rw [add_zero] at h
    rw [←mul_zero (X:ℝ),←mul_add]
    apply l1_l2 _ hx (by positivity) le_rfl
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    simpa [mul_assoc] using h

theorem box_l1 {e : ℝ} (he : 0<e) (hgrh : StepWindowPrimeBlock.GRH) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {H Y Z q : ℕ} [NeZero q], sizes X H → X≤2*Y → Y≤X → q≤X →
      2≤Z → Z≤X → ((X:ℝ)^e)^8≤Z → ∀ (l u : Fin (k+1) → ℝ) (χ : DirichletCharacter ℂ q),
      (∑ y∈(Ico Y (2*Y)).image (·+2),‖delta (primeBox (3*X) Z H l u) χ y H‖) ≤
        X*((X:ℝ)^e*Real.sqrt H)+(@ite ℝ (χ=1) (FunLike.toDecidableEq χ 1) ((X:ℝ)*(H/((X:ℝ)^e)^3)) 0) := by
  obtain ⟨C,hC,h⟩ := primeBox_var hgrh k
  filter_upwards [log_pay (mul_pos he (by norm_num : (0:ℝ)<2)) C hC (8*(k+1)),
    eventually_ge_atTop (1:ℕ)] with X hm hx H Y Z q _ hs hy hy' hq hz hz' ht l u χ
  have hcard : ((Ico Y (2*Y)).image (·+2)).card ≤ X := by
    apply card_image_le.trans
    rw [Nat.card_Ico]
    omega
  apply basic_l1 _ hcard ht (by positivity)
  rw [sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
  apply (h hs hy hy' hq hz hz' l u χ).trans
  apply mul_le_mul_of_nonneg_right _ (by split <;> positivity)
  rw [mul_comm C,mul_assoc,←Real.rpow_mul_natCast (Nat.cast_nonneg X),Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg X)

theorem cost_absorb {Q X H : ℕ} {e : ℝ} (he : 0<e) (hx : 1≤X) (hs : sizes X H)
    (hq : (Q:ℝ)≤(X:ℝ)^(1/3-4*e)) (ha : (harmonic Q:ℝ)^2 ≤ (X:ℝ)^e) :
    Q*(X*((X:ℝ)^e*Real.sqrt H))+(harmonic Q:ℝ)^2*(X*(H/((X:ℝ)^e)^3)) ≤
      H * (X:ℝ)^(-e) * (3*(X:ℝ)^(1-e)) := by
  let T := (X:ℝ)^e
  have hp : (0:ℝ)<X := Nat.cast_pos.mpr hx
  have ht : 1≤T := Real.one_le_rpow (Nat.one_le_cast.mpr hx) he.le
  have ht' : 0<T := zero_lt_one.trans_le ht
  have hQ : (Q:ℝ)*T^4 ≤ 2*Real.sqrt H := by
    unfold T
    rw [←Real.rpow_mul_natCast hp.le]
    apply le_trans _ (root_len hs)
    apply (mul_le_mul_of_nonneg_right hq (by positivity)).trans_eq
    rw [←Real.rpow_add hp,Nat.cast_ofNat]
    congr 1
    ring
  rw [Real.rpow_neg hp.le,Real.rpow_sub hp,Real.rpow_one]
  change (Q:ℝ)*(X*(T*Real.sqrt H))+(harmonic Q:ℝ)^2*(X*(H/T^3)) ≤ H*T⁻¹*(3*(X/T))
  field_simp
  have heq := Real.sq_sqrt (Nat.cast_nonneg H)
  have hh := mul_le_mul_of_nonneg_right hQ (Real.sqrt_nonneg H)
  have hlow : Q*T^4*Real.sqrt H ≤ 2*H := by linarith only [hh,heq]
  have hhh : (harmonic Q:ℝ)^2 ≤ T := ha
  nlinarith only [hlow,mul_le_mul_of_nonneg_left hhh (Nat.cast_nonneg H),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg H)]

end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalMain
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

variable {g : Trial} {z H X D q r y : ℕ} {E : ℝ} {R : (p : ℕ) → Finset (ZMod p)}
open Real

def vM (H : ℕ) : Weight := ⟨ArithmeticFunction.vonMangoldt,fun _ => H⟩
def eta : ℝ := 1/100
theorem eta_pos : 0<eta := by norm_num [eta]

def price0 (X H : ℕ) := X*((X:ℝ)^eta*sqrt H)+ (X:ℝ)*(H/((X:ℝ)^eta)^3)

def Regular (X H a : ℕ) (v : Weight) := ∀ (q : ℕ) [NeZero q],q≤X →
    ∑ t∈targets X, ‖delta v (1:DirichletCharacter ℂ q) (offset H a t) H‖ ≤ 2*price0 X H

theorem pull_sum (hs : sizes X H) {f : ℕ → ℝ} (hf : ∀ y,0≤f y)
    (h : ∀ Y : ℕ,X≤2*Y → Y≤X → ∑ y∈Ico Y (2*Y),f y ≤ E) :
    ∑ t∈targets X,f (start t H) ≤ 2*E := by
  have h₀ := hs.1
  have h₁ := hs.2.1
  let V := (Ico (start X H) (2*start X H)) ∪ Ico X (2*X)
  have he : (targets X).image (fun t => start t H)⊆V := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    obtain ⟨ht,hT⟩ := mem_Icc.mp (mem_filter.mp ht).1
    simp only [V,start,mem_union,mem_Ico]
    omega
  have hi : Set.InjOn (fun t => start t H) (↑(targets X):Set ℕ) := by
    intro a ha b hb hab
    have ha' := (mem_Icc.mp (mem_filter.mp ha).1).1
    have hb' := (mem_Icc.mp (mem_filter.mp hb).1).1
    change start a H=start b H at hab
    unfold start at hab
    omega
  rw [←sum_image (f:=f) hi]
  apply (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => hf _)).trans
  rw [two_mul]
  apply le_trans _ (add_le_add (h (start X H) (by unfold start;omega) (by unfold start;omega))
    (h X (by omega) le_rfl))
  rw [←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun y _ => hf y))

theorem box_regular :
    ∀ᶠ X : ℕ in atTop, ∀ {H Z : ℕ},sizes X H → 2≤Z → Z≤X → ((X:ℝ)^eta)^8≤Z →
      ∀ (l u : Fin 3 → ℝ),Regular X H 2 (primeBox (3*X) Z H l u) := by
  have hgrh : StepWindowPrimeBlock.GRH := by
    intro q _ χ s h₁ h₂ h
    exact LFunction_eq_zero_re q χ s h₁ h₂ h
  filter_upwards [Sw.box_l1 eta_pos hgrh 2] with X h H Z hs hz hz' ht l u q _ hq
  apply pull_sum (f:=fun y =>
    ‖delta (primeBox (3*X) Z H l u) (1:DirichletCharacter ℂ q) (y+2) H‖) hs (fun _ => norm_nonneg _)
  intro Y hy hy'
  have he := h hs hy hy' hq hz hz' ht l u (1:DirichletCharacter ℂ q)
  rw [sum_image (fun _ _ _ _ he => Nat.add_right_cancel he),ite_eq_left rfl] at he
  exact he
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalPrincipal
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open ChenMoving.Interval WindowGrhArithmetic WindowGrhClasses WindowGrhBound
open Real

theorem vm_regular : ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,sizes X H → Regular X H 0 (vM H) := by
  let C := 1080*classConst*(Real.log 48+4+1/(eta/4))^4
  have ht := (tendsto_rpow_atTop eta_pos).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop C,eventually_ge_atTop (2200000000000000000:ℕ)]
    with X hC hx H hs q _ hq
  let χ := (1:DirichletCharacter ℂ q)
  apply pull_sum (f:=fun y => ‖delta (vM H) χ y H‖) hs (fun _ => norm_nonneg _)
  intro Y hy hy'
  have he := AP.variance eta_pos hs hx hy hy' (NeZero.pos q) hq χ
  have heq (y : ℕ) : delta (vM H) χ y H = AP.excess χ y H := by
    simp only [delta,vM,AP.excess,Complex.ofReal_natCast]
  simp_rw [heq]
  have hL : (Ico Y (2*Y)).card≤X := by rw [Nat.card_Ico];omega
  unfold price0
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  rw [←add_zero ((X:ℝ)^eta * sqrt H)]
  apply l1_l2 _ hL (by positivity) le_rfl
  rw [mul_pow,Real.sq_sqrt (by positivity),zero_pow (by decide),add_zero]
  exact he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by positivity)).trans_eq (by
        simp only [Function.comp_apply];ring))

open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}

theorem main_rate (hx : Count s X 1) (hh : Count s H (2/3)) :
    Rate s (fun i => 2*price0 (X i) (H i)) (1+2/3-3*eta) := by
  have hu := hx.rate.real eta
  have hm := (hh.rate.real (1/2)).congr
    (g:=fun i => sqrt (H i)) (Eventually.of_forall fun i => (Real.sqrt_eq_rpow _).symm)
  exact (((hx.rate.mul (hu.mul hm)).add
    (hx.rate.mul (hh.rate.div (hu.pow 3)))).smul (by norm_num : (0:ℝ)<2)).adjust
    (by norm_num [eta])
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelDisk
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

abbrev Nodes (N : ℕ) := (range N ×ˢ range N) ×ˢ range (2*N)
def freq (p : (ℕ×ℕ)×ℕ) := ((p.1.1:ℤ)+p.1.2-p.2)
def spectrum (N : ℕ) := (Nodes N).image freq

theorem width {N : ℕ} {m : ℤ} (hm : m∈spectrum N) : radius N m := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  simp only [Nodes,mem_product,mem_range] at hp
  unfold radius freq
  rw [abs_le]
  omega

theorem disk_sum (N : ℕ) (x : ℝ) : disk N x=∑p∈Nodes N,wave (freq p) x := by
  rw [disk,sq,seq,seq,map_sum,sum_mul_sum]
  simp only [sum_mul,Nodes,sum_product,freq]
  simp only [mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [show wave i x * wave j x = wave (i+j) x by
    unfold wave;rw [←Complex.exp_add];push_cast;ring_nf,wave_diff]

theorem disk_sum_grid {N : ℕ} (hN : 0<N) (x : ℝ) :
    ∑ j∈range (4*N),disk N (x-θ N j) = 4*(N:ℂ)*N*N := by
  simp_rw [disk_sum]
  rw [sum_comm]
  calc
    _ = ∑ p∈Nodes N, if freq p=0 then 4*(N:ℂ) else 0 := by
      refine sum_congr rfl fun p hp => orth hN x (width (mem_image_of_mem _ hp))
    _ = ∑ i∈range N,∑ l∈range N,4*(N:ℂ) := by
      rw [sum_product,sum_product]
      refine sum_congr rfl fun i hi => sum_congr rfl fun l hl => ?_
      simp only [mem_range] at hi hl
      rw [sum_eq_single_of_mem (i+l) (mem_range.mpr (by omega))]
      · simp [freq]
      · intro k _ hk
        exact ite_eq_right (by unfold freq;simp only;omega)
    _ = _ := by simp;ring

def smooth (N : ℕ) (u : ℕ → ℂ) (x : ℝ) :=
    (∑ j∈range (4*N), u j * disk N (x-θ N j))/(4*(N:ℂ)*N*N)

def coef (N : ℕ) (u : ℕ → ℂ) (m : ℤ) :=
    (∑ p∈(Nodes N).filter (fun p => freq p=m),
       ∑ j∈range (4*N), u j * conj (wave (freq p) (θ N j)))/(4*(N:ℂ)*N*N)

theorem smooth_poly (N : ℕ) (u : ℕ → ℂ) (x : ℝ) :
    smooth N u x = poly (spectrum N) (coef N u) x := by
  unfold smooth poly coef
  simp_rw [div_mul_eq_mul_div]
  rw [←sum_div]
  congr 1
  simp_rw [disk_sum,mul_sum,wave_sub]
  rw [sum_comm]
  simp_rw [sum_mul]
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g:=freq) (s:=Nodes N) (t:=spectrum N)
      (fun p hp => mem_image_of_mem _ hp) (fun p =>
        ∑ j∈range (4*N), u j * conj (wave (freq p) (θ N j)) * wave (freq p) x)).symm |>.trans ?_
  · exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => by ring
  · refine sum_congr rfl fun m _ => sum_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2]

end Kernel

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelApprox
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

variable {N : ℕ} {V W : ℝ} {u : ℕ → ℂ} {x : ℝ}

theorem smooth_le (hn : 0<N)
    (h : ∀ j∈range (4*N),‖u j‖*‖seq (2*N) (x-θ N j)‖≤V) :
    ‖smooth N u x‖≤V/N := by
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  rw [smooth,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,
    show ‖(4:ℂ)‖=4 by norm_num]
  rw [div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ j∈range (4*N), V*‖seq N (x-θ N j)‖^2) ?_ ?_)
  · apply sum_le_sum
    intro j hj
    rw [disk,norm_mul,norm_mul,norm_pow,RCLike.norm_conj,mul_left_comm,mul_comm]
    exact mul_le_mul_of_nonneg_right (h j hj) (sq_nonneg _)
  · rw [←mul_sum,seq_mass hn]
    exact le_of_eq (by field_simp)

theorem uniform_le (hn : 0<N) (hu : ∀ j∈range (4*N), ‖u j‖≤1) (x : ℝ) :
    ‖smooth N u x‖≤2 := by
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  refine (smooth_le (u:=u) (x:=x) (V:=2*N) hn ?_).trans (by field_simp;exact le_rfl)
  intro j hj
  refine (mul_le_of_le_one_left (norm_nonneg _) (hu j hj)).trans ?_
  simpa using seq_le (2*N) (x-θ N j)

theorem coef_le (hn : 0<N) (hu : ∀ j∈range (4*N), ‖u j‖≤1) :
    mass (spectrum N) (coef N u)≤4 := by
  have hp : 0<2*π := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [←parseval]
  have hi := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun x => ‖poly (spectrum N) (coef N u) x‖^2)
      (g:=fun _ => (4:ℝ)) hp.le (Continuous.intervalIntegrable ((poly_cont _ _).norm.pow 2) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x _ => by
        rw [←smooth_poly]
        nlinarith [uniform_le hn hu x,norm_nonneg (smooth N u x)])
  simpa [intervalIntegral.integral_const,smul_eq_mul] using hi

theorem recover (hn : 0<N) (u : ℕ → ℂ) (a : ℂ) (x : ℝ) :
    smooth N (fun j => u j - a) x = smooth N u x - a := by
  have hn' : (N:ℂ)≠0 := by exact_mod_cast hn.ne'
  simp only [smooth,sub_mul,sum_sub_distrib,←mul_sum,disk_sum_grid hn]
  field_simp

theorem approximate (hn : 0<N) {a : ℂ} (hv : 0≤V) (hw : 0≤W)
    (hx : |x-π|≤2)
    (h : ∀ j∈range (4*N), ‖u j-a‖≤V*|x-θ N j|+W) :
    ‖smooth N u x - a‖ ≤ 32*V/N + 2*W := by
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  rw [←recover hn]
  refine (smooth_le (V:=V*32 + W*(2*N)) hn ?_).trans (by field_simp;exact le_of_eq (by ring))
  intro j hj
  have hθ : θ N j ∈ Set.Icc (0:ℝ) (2*π) := by
    unfold θ
    have hj' : (j:ℝ) < 4*N := by exact_mod_cast mem_range.mp hj
    refine ⟨by positivity,?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    gcongr
  have hd : |x-θ N j|≤2*π-1 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith [hθ.1,hθ.2,Real.pi_gt_three]
  refine (mul_le_mul_of_nonneg_right (h j hj) (norm_nonneg _)).trans ?_
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (decay hd _) hv)
    (mul_le_mul_of_nonneg_left (by simpa using seq_le (2*N) (x-θ N j)) hw)

end Kernel

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelBlock
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

def slab (H : ℕ) (c : ℕ → ℂ) (n : ℕ) :=
    ∑ j∈Ioc (n+H) (n+2*H),c j

def normSlab (H : ℕ) (c : ℕ → ℂ) (n : ℕ) := slab H c n / (H:ℂ)

variable {c : ℕ → ℂ}

theorem short_sum (hc : ∀ j, ‖c j‖≤1) {a b : ℕ} (h : a≤b) :
    ‖∑ j∈Ioc a b,c j‖ ≤ (b:ℝ)-a := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (s:=Ioc a b) fun i _ => hc i).trans ?_)
  simp [Nat.card_Ioc,Nat.cast_sub h]

theorem slab_le (hc : ∀ j, ‖c j‖≤1) (H n : ℕ) :
    ‖slab H c n‖≤H := by
  refine (short_sum hc (a:=n+H) (b:=n+2*H) (by omega)).trans ?_
  push_cast;linarith

theorem normSlab_le (hc : ∀ j, ‖c j‖≤1) {H : ℕ} (hH : 0<H) (n : ℕ) :
    ‖normSlab H c n‖≤1 := by
  rw [normSlab,norm_div,Complex.norm_natCast]
  exact div_le_one_of_le₀ (slab_le hc _ _) (by positivity)

def primitive (c : ℕ → ℂ) (a : ℕ) := ∑ j∈Ioc 0 a,c j

theorem segment {a b : ℕ} (h : a≤b) :
    primitive c b - primitive c a = ∑j∈Ioc a b,c j := by
  have hu : Ioc (0:ℕ) b = Ioc 0 a ∪ Ioc a b := by
    ext; simp;omega
  have hd : Disjoint (Ioc 0 a) (Ioc a b) := by
    rw [disjoint_left];simp;omega
  rw [primitive,primitive,hu,sum_union hd,add_sub_cancel_left]

theorem primitive_le (hc : ∀ j, ‖c j‖≤1) (a b : ℕ) :
    ‖primitive c a - primitive c b‖≤|(a:ℝ)-b| := by
  rcases le_total b a with h|h
  · rw [segment h]
    exact (short_sum hc h).trans (le_abs_self _)
  · rw [norm_sub_rev,abs_sub_comm,segment h]
    exact (short_sum hc h).trans (le_abs_self _)

theorem slab_sub (hc : ∀ j, ‖c j‖≤1) (a b H : ℕ) :
    ‖slab H c a - slab H c b‖≤2*|(a:ℝ)-b| := by
  unfold slab
  rw [←segment (show a+H≤a+2*H by omega),←segment (show b+H≤b+2*H by omega),sub_sub_sub_comm]
  refine (norm_sub_le ..).trans ((add_le_add (primitive_le hc _ _) (primitive_le hc _ _)).trans ?_)
  push_cast
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,two_mul]

theorem normSlab_sub (hc : ∀ j, ‖c j‖≤1) (a b H : ℕ) :
    ‖normSlab H c a - normSlab H c b‖≤2*|(a:ℝ)-b|/H := by
  rw [normSlab,normSlab,←sub_div,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (slab_sub hc a b H) (by positivity)

end Kernel

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelIndex
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

def index (X : ℝ) (x : ℝ) := ⌊X*exp (x-π)⌋₊

def angle (X : ℝ) (n : ℕ) := π + log (n/X)

theorem angle_ok {X : ℝ} {n : ℕ} (hX : 0<X) (hl : X≤3*n) (hu : (n:ℝ)≤3*X) :
    |angle X n - π| ≤ 2 ∧ index X (angle X n) = n := by
  have hn : (0:ℝ)<n := by linarith
  unfold index angle
  rw [add_sub_cancel_left,exp_log (by positivity),mul_div_cancel₀ _ hX.ne',Nat.floor_natCast]
  have h1 := Real.log_le_sub_one_of_pos (show 0<(n:ℝ)/X by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0<((n:ℝ)/X)⁻¹ by positivity)
  rw [log_inv,inv_div] at h2
  refine ⟨abs_le.mpr ⟨?_,?_⟩,rfl⟩
  · linarith [(div_le_iff₀ hn).mpr hl]
  · linarith [(div_le_iff₀ hX).mpr hu]

theorem exp_sub_le {x y : ℝ} (hx : x≤2*π) :
    exp (x-π) - exp (y-π) ≤ exp π * |x-y| := by
  have h := Real.add_one_le_exp (y-π-(x-π))
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  have e := exp_le_exp.mpr (show x-π≤π by linarith)
  refine le_trans (b:=exp (x-π) * |x-y|) ?_
    (mul_le_mul_of_nonneg_right e (abs_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (exp_pos (x-π)).le]

theorem index_sub {x y X : ℝ} (hX : 0<X) (hx : x≤2*π) (hy : y≤2*π) :
    |(index X x:ℝ)-index X y| ≤ X*exp π*|x-y|+1 := by
  have ha (u v : ℝ) (hu : u≤2*π) :
      (index X u:ℝ) - index X v ≤ X*exp π*|u-v|+1 := by
    have h := mul_le_mul_of_nonneg_left (exp_sub_le (y:=v) hu) hX.le
    unfold index
    linarith [Nat.floor_le (show 0≤X*exp (u-π) by positivity),
      Nat.lt_floor_add_one (X*exp (v-π))]
  have h := ha y x hy
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith,ha x y hx⟩

def raw (X : ℝ) (N H : ℕ) (c : ℕ → ℂ) := fun j => normSlab H c (index X (θ N j))
def tol (X : ℝ) (N H : ℕ) := 32*(2*(X*exp π)/H)/N + 2*(2/(H:ℝ))

theorem slab_approx {N H n : ℕ} {X : ℝ} {c : ℕ → ℂ} (hN : 0<N)
    (hX : 0<X) (hl : X≤3*n) (hu : (n:ℝ)≤3*X) (hc : ∀ j,‖c j‖≤1) :
    ‖smooth N (raw X N H c) (angle X n)-normSlab H c n‖ ≤ tol X N H := by
  obtain ⟨ha,hi⟩ := angle_ok hX hl hu
  apply approximate hN (V:=2*(X*exp π)/H) (W:=2/(H:ℝ)) (by positivity) (by positivity) ha
  intro j hj
  have ht : θ N j≤2*π := by
    unfold θ
    have hj' : (j:ℝ)<4*N := by exact_mod_cast mem_range.mp hj
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    gcongr
  have hx : angle X n ≤ 2*π := by linarith [(abs_le.mp ha).2,pi_gt_three]
  have h := index_sub hX ht hx
  rw [hi,abs_sub_comm (θ N j)] at h
  have e := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by norm_num : (0:ℝ)≤2)) (Nat.cast_nonneg H)
  exact (normSlab_sub hc _ _ _).trans (e.trans_eq (by ring))

end Kernel

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelTest
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

def shift (a : ℤ → ℂ) (z : ℝ) (m : ℤ) := a m * wave m (π+z)

theorem mass_shift (F : Finset ℤ) (a : ℤ → ℂ) (z : ℝ) :
    mass F (shift a z)=mass F a := by simp [mass,shift,wave_unit]

theorem work_shift {X Y : ℝ} (hX : 0<X) (hY : 0<Y) {n : ℕ} (hn : 0<n)
    (F : Finset ℤ) (a : ℤ → ℂ) :
    poly F a (angle X n) = poly F (shift a (log Y-log X)) (log (n/Y)) := by
  have hp : (n:ℝ)≠0 := by positivity
  rw [angle,log_div hp hX.ne',log_div hp hY.ne',
    show π+(log n-log X) = (π+(log Y-log X))+(log n-log Y) by ring]
  simp only [poly,shift,wave_add,mul_assoc]

theorem slab_poly {X Y : ℝ} {N H : ℕ} {c : ℕ → ℂ} (hN : 0<N) (hH : 0<H)
    (hX : 0<X) (hY : 0<Y) (hc : ∀ j,‖c j‖≤1) :
    ∃ a : ℤ → ℂ, mass (spectrum N) a≤4 ∧ ∀ n : ℕ, X≤3*n → (n:ℝ)≤3*X →
      ‖poly (spectrum N) a (log (n/Y))-normSlab H c n‖≤tol X N H := by
  let u := raw X N H c
  have hu : ∀ j∈range (4*N), ‖u j‖≤1 := fun j _ => normSlab_le hc hH _
  refine ⟨shift (coef N u) (log Y-log X),by rw [mass_shift]; exact coef_le hN hu,?_⟩
  intro n hl ht
  have hn : 0<n := by
    by_contra! h
    have : (n:ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  rw [←work_shift hX hY hn,←smooth_poly]
  exact slab_approx hN hX hl ht hc

theorem spectrum_band {N : ℕ} (hN : 0<N) :
    band (spectrum N) (1/(2*(N:ℝ))) := by
  intro m hm
  have h : |(m:ℝ)|≤2*N := by exact_mod_cast (show |m|≤2*(N:ℤ) from width hm)
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact h

theorem peel {F : Finset ℤ} {a : ℤ → ℂ} {P : ℝ} (hP : 0<P) (h : mass F a ≤ 4) :
    ∃ S : Finset ℤ, S ⊆ F ∧ Budget S 4 P a ∧ ∑ m∈F\S,‖a m‖≤4/P := by
  let S := F.filter (fun m => ‖a m‖≤P)
  have hs : S ⊆ F := filter_subset _ _
  have hb : mass S a≤ mass F a :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
  refine ⟨S,hs,⟨hb.trans h,fun _ hi => (mem_filter.mp hi).2⟩,?_⟩
  rw [le_div_iff₀ hP,sum_mul]
  apply le_trans _ h
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=F) (t:=S))
    (f:=fun m => ‖a m‖^2) fun _ _ _ => sq_nonneg _)
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm,hs'⟩ := mem_sdiff.mp hm
  have hn : P≤‖a m‖ := le_of_not_ge (fun he => hs' (mem_filter.mpr ⟨hm,he⟩))
  rw [sq]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

end Kernel

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelApply
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

variable {ι : Type*} {U : Finset ι} {A B P : ℝ} {N : ℕ}
    {b : ι → ℂ} {x : ι → ℝ}

def Modest (U : Finset ι) (b : ι → ℂ) (x : ι → ℝ) (N : ℕ) (A : ℝ) :=
    ∀ m : ℤ,radius N m → ‖∑ i∈U,b i * wave m (x i)‖ ≤ A

def Diffuse (U : Finset ι) (b : ι → ℂ) (x : ι → ℝ) (N : ℕ) (P B : ℝ) :=
    ∀ (F : Finset ℤ) (a : ℤ → ℂ), band F (1/(2*(N:ℝ))) → Budget F 4 P a →
      ‖∑ i∈U,b i * poly F a (x i)‖ ≤ B

theorem Modest.small (h : Modest U b x N A) {F : Finset ℤ} (hf : F⊆spectrum N)
    (a : ℤ → ℂ) :
    ‖∑ i∈U,b i * poly F a (x i)‖ ≤ (∑ n∈F,‖a n‖)*A := by
  simp only [poly,mul_sum]
  rw [sum_comm,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun m hm => ?_))
  simp_rw [mul_left_comm (b _) (a m)]
  rw [←mul_sum,norm_mul]
  exact mul_le_mul_of_nonneg_left (h m (width (hf hm))) (norm_nonneg _)

theorem apply_estimates (hN : 0<N) (hP : 0<P) (hA : 0≤A)
    (h : Modest U b x N A) (g : Diffuse U b x N P B)
    {a : ℤ → ℂ} (ha : mass (spectrum N) a ≤ 4) :
    ‖∑ i∈U,b i * poly (spectrum N) a (x i)‖ ≤ 4/P*A+B := by
  obtain ⟨S,hs,hb,hm⟩ := peel hP ha
  have he (u : ℝ) : poly (spectrum N) a u = poly (spectrum N\S) a u + poly S a u :=
    (sum_sdiff hs).symm
  simp_rw [he,mul_add]
  rw [sum_add_distrib]
  exact (norm_add_le ..).trans (add_le_add ((h.small sdiff_subset a).trans
    (mul_le_mul_of_nonneg_right hm hA)) (g _ _ (fun _ hi => spectrum_band hN _ (hs hi)) hb))

def time (n : ι → ℕ) (Y : ℝ) (i : ι) := log (n i / Y)

theorem transfer {X Y : ℝ} {n : ι → ℕ} {H : ℕ} {c : ℕ → ℂ}
    (hX : 0<X) (hY : 0<Y) (hN : 0<N) (hH : 0<H)
    (hP : 0<P) (hA : 0≤A) (hc : ∀ j, ‖c j‖≤1)
    (hn : ∀ i∈U,X≤3*n i ∧ (n i:ℝ)≤3*X)
    (h : Modest U b (time n Y) N A) (g : Diffuse U b (time n Y) N P B) :
    ‖∑ i∈U,b i * normSlab H c (n i)‖ ≤ (∑ i∈U,‖b i‖)*tol X N H+(4/P*A+B) := by
  obtain ⟨a,ha,he⟩ := slab_poly hN hH hX hY hc
  let f := fun i => b i * poly (spectrum N) a (time n Y i)
  have ht : ‖∑ i∈U,f i‖ ≤ 4/P*A+B := apply_estimates hN hP hA h g ha
  apply le_trans (norm_le_norm_sub_add _ (∑ i∈U,f i))
  refine add_le_add ?_ ht
  rw [norm_sub_rev,←sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i hi => ?_))
  unfold f
  rw [←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (he _ (hn i hi).1 (hn i hi).2) (norm_nonneg _)

end Kernel

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelWindow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

def unit (z : ℂ) := (‖z‖:ℂ)/z

theorem unit_norm (z : ℂ) : ‖unit z‖≤1 := by
  by_cases hz : z=0
  · simp [hz,unit]
  · simp [unit,div_self (norm_ne_zero_iff.mpr hz)]

theorem unit_mul (z : ℂ) : z * unit z = ↑‖z‖ := by
  by_cases hz : z=0
  · simp [hz]
  · exact mul_div_cancel₀ _ hz

variable {ι : Type*} {U : Finset ι} {A B P : ℝ} {N H : ℕ}
    {b : ι → ℂ} {n : ι → ℕ}

def windows (U : Finset ι) (b : ι → ℂ) (n : ι → ℕ) (H T : ℕ) :=
    ∑ i∈U,if T∈Ioc (n i+H) (n i+2*H) then b i else 0

theorem rewind (U : Finset ι) (b : ι → ℂ) (n : ι → ℕ) (H : ℕ) (V : Finset ℕ)
    (c : ℕ → ℂ) :
    ∑ T∈V,windows U b n H T * c T =
    ∑ i∈U,b i * slab H (fun T => if T∈V then c T else 0) (n i) := by
  simp only [windows,slab,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_filter,←sum_filter,←mul_sum]
  congr 2
  ext
  simp [and_comm]

theorem trace_windows (hH : 0<H) (U : Finset ι) (b : ι → ℂ)
    (n : ι → ℕ) (V : Finset ℕ) :
    ∃ c : ℕ → ℂ, (∀ j,‖c j‖≤1) ∧
       ∑ T∈V, ‖windows U b n H T‖ = H * ‖∑ i∈U,b i * normSlab H c (n i)‖ := by
  let g := fun T => unit (windows U b n H T)
  let c := fun T => if T∈V then g T else 0
  have h : ∀ j,‖c j‖≤1 := by
    intro j
    by_cases hj : j∈V
    · simp only [c,ite_eq_left hj];exact unit_norm _
    · simp [c,hj]
  refine ⟨c,h,?_⟩
  have he : (H:ℂ) * (∑ i∈U,b i * normSlab H c (n i)) =
      ↑(∑ T∈V, ‖windows U b n H T‖) := by
    simp only [Complex.ofReal_sum,←unit_mul]
    rw [rewind]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [normSlab,mul_left_comm,mul_div_cancel₀ _ (by exact_mod_cast hH.ne' : (H:ℂ)≠0)]
  have hh := congrArg norm he
  rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hh
  exact hh.symm

theorem totals {X Y : ℝ}
    (hX : 0<X) (hY : 0<Y) (hN : 0<N) (hH : 0<H)
    (hP : 0<P) (hA : 0≤A) (hn : ∀ i∈U,X≤3*n i ∧ (n i:ℝ)≤3*X)
    (h : Modest U b (time n Y) N A) (g : Diffuse U b (time n Y) N P B) (V : Finset ℕ) :
    ∑ T∈V, ‖windows U b n H T‖ ≤ H * ((∑ i∈U,‖b i‖)*tol X N H+(4/P*A+B)) := by
  obtain ⟨c,hc,he⟩ := trace_windows hH U b n V
  rw [he]
  exact mul_le_mul_of_nonneg_left (transfer hX hY hN hH hP hA hc hn h g) (by positivity)

end Kernel

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelTune
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

def pick (X L M : ℝ) (H : ℕ) := ⌈256 * M*X*exp π/(L*H)+1⌉₊
def finer (N : ℕ) := ⌈4*π*N+1⌉₊
def delta (N : ℕ) := 2*π / finer N

theorem fine {N : ℕ} (hn : 0<N) :
    delta N * finer N=2*π ∧ 0 < delta N ∧ delta N≤1/(2*N) := by
  have he := ceil_large (4*π*N)
  change 4*π*N≤(finer N:ℝ) at he
  have h : (0:ℝ)<finer N := (by positivity : (0:ℝ)<4*π*N).trans_le he
  unfold delta
  refine ⟨div_mul_cancel₀ _ h.ne',by positivity,?_⟩
  rw [div_le_div_iff₀ h (by positivity)]
  linarith

theorem tune {X L M : ℝ} {H : ℕ} (hx : 0<X) (hl : 0<L) (hm : 0<M) (hh : 0<H)
    (hh' : M * 4 / H ≤ L/4) :
    M*tol X (pick X L M H) H ≤ L/2 := by
  let N := pick X L M H
  have hn : 256*M*X*exp π/(L*H)≤N := ceil_large _
  have hp : (0:ℝ)<N := (by positivity : 0<256*M*X*exp π/(L*H)).trans_le hn
  have h : M * (32*(2*(X*exp π)/H)/N) ≤ L/4 := by
    rw [div_le_iff₀ (by positivity)] at hn
    field_simp
    linarith only [hn]
  rw [tol,mul_add,show M*(2*(2/(H:ℝ)))=M*4/H by ring]
  exact (add_le_add h hh').trans_eq (by ring)

variable {ι : Type*} {s : Scale ι} {H N : ι → ℕ} {L M : ι → ℝ}

theorem fine_rate (hN : Count s N (1/3)) :
    Count s (fun i => finer (N i)) (1/3) ∧ Rate s (fun i => delta (N i)) (-(1/3)) := by
  have he : Count s (fun i => finer (N i)) (1/3) :=
    (((s.fixed (by positivity : (0:ℝ)<4*π)).mul hN.rate).adjust (by norm_num)).integer (by norm_num)
  exact ⟨he,((s.fixed (by positivity : (0:ℝ)<2*π)).div he.rate).adjust (by norm_num)⟩

theorem choose_rate (hH : Count s H (2/3)) (hL : Rate s L 1) (hM : Rate s M 1) :
    Count s (fun i => pick (s.X i) (L i) (M i) (H i)) (1/3) ∧
    ∀ᶠ i in s.l, M i*tol (s.X i) (pick (s.X i) (L i) (M i) (H i)) (H i)≤L i/2 := by
  have ht := ((((s.fixed (by norm_num : (0:ℝ)<256)).mul hM).mul s.rate).mul
      (s.fixed (exp_pos π))).div (hL.mul hH.rate)
  refine ⟨(ht.adjust (show 0+1+1+0-(1+2/3:ℝ)=1/3 by norm_num)).integer (by norm_num),?_⟩
  have h₄ := s.fixed (by norm_num : (0:ℝ)<4)
  have hp := ((hM.mul h₄).div hH.rate).lt (hL.div h₄) (by norm_num)
  filter_upwards [s.rate.pos,hH.pos,hL.pos,hM.pos,hp] with i hx hH hL hM hp
  exact tune hx hL hM hH hp.le

end Kernel

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelBound
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

variable {ι α : Type*} {s : Scale ι} {n : ι → α → ℕ} {b : ι → α → ℂ} {U : ι → Finset α}
  {H : ι → ℕ} {L M Y : ι → ℝ}

def Tested (s : Scale ι) (U : ι → Finset α) (b : ι → α → ℂ)
    (n : ι → α → ℕ) (Y : ι → ℝ) :=
  ∀ N : ι → ℕ, Count s N (1/3) →
    ∃ (u a v : ℝ) (A B P : ι → ℝ), a+u<1 ∧ v<1 ∧
      Rate s A a ∧ Rate s B v ∧ Rate s P (-u) ∧
      ∀ᶠ i in s.l, Modest (U i) (b i) (time (n i) (Y i)) (N i) (A i) ∧
        Diffuse (U i) (b i) (time (n i) (Y i)) (N i) (P i) (B i)

theorem bound (hH : Count s H (2/3)) (hL : Rate s L 1) (hM : Rate s M 1)
    (hY : ∀ᶠ i in s.l,0<Y i)
    (hn : ∀ᶠ i in s.l,∀ j∈U i, s.X i≤3*n i j ∧ (n i j:ℝ)≤3*s.X i)
    (hb : ∀ᶠ i in s.l,(∑ j∈U i, ‖b i j‖)≤M i)
    (he : Tested s U b n Y) :
    ∀ᶠ i in s.l, ∀ V : Finset ℕ,
      ∑ T∈V, ‖windows (U i) (b i) (n i) (H i) T‖ < H i * L i := by
  obtain ⟨hN,ht⟩ := choose_rate hH hL hM
  obtain ⟨u,a,v,A,B,P,ha,hv,hA,hB,hP,hh⟩ := he _ hN
  have hf := s.fixed (by norm_num : (0:ℝ)<4)
  have h₂ := s.fixed (by norm_num : (0:ℝ)<2)
  have hc := ((((hf.div hP).mul hA).add hB)).lt (hL.div h₂)
    (max_lt (by linarith only [ha]) (by linarith only [hv]))
  filter_upwards [s.rate.pos,hN.pos,hH.pos,hP.pos,hA.pos,hY,hn,hb,hh,ht,hc]
    with i hx hN hH hP hA hY hn hb hh ht hc
  intro V
  refine lt_of_le_of_lt (totals hx hY hN hH hP hA.le hn hh.1 hh.2 V) ?_
  apply mul_lt_mul_of_pos_left _ (by positivity)
  refine (add_lt_add_of_le_of_lt ((mul_le_mul_of_nonneg_right hb
    (by unfold tol;positivity)).trans ht) hc).trans_eq ?_
  ring

end Kernel

end ChenMoving.Mellin
end
end
