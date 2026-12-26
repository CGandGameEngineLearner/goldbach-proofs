import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup009
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup001
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup005
import Mathlib

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselBase
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}
variable {S T N B L F Z i l₁ : ℕ}
variable {P : ℕ} {f : Lift → ℤ}
variable {G : Grid} {o : Bool}

def base (G : Grid) : Grid := {G with S:=1,ps:=by norm_num}

abbrev Low (G : Grid) := G.R.natAbs

theorem plain (hp : Stack k d R (Low G) G.top F S B T J Z 0 0 p) :
    Valid (base G) k d R p := by
  obtain ⟨hp,hs,ht⟩ := hp
  rw [Chunks] at hs ht
  have hn := hp.n₀
  have hv := hp.v₀
  have hN := hp.n₁
  have hV := hp.v₁
  simp only [Low,Grid.top,Int.natCast_natAbs,abs_of_pos G.pr,
    abs_of_pos (mul_pos G.pt G.pr)] at hn hv hN hV
  exact ⟨⟨hp.toData,hn,hv,ht.ge,hs.ge,hN,hV,by change p.t≤G.A*1;rw [ht,mul_one];exact G.pa,
    by change p.s≤G.A*1;rw [hs,mul_one];exact G.pa⟩,hp.toNatural⟩

theorem contact (hp : Stack k d R (Low G) G.top F S B T J Z 0 0 p)
    (hq : Stack k d R (Low G) G.top F S B T J Z 0 0 q)
    (ha : a≤(Q:ℝ)*(G.K*G.R:ℤ))
    (hc : b*(G.top:ℝ)^2≤(Q:ℝ)*(G.R*radius (base G) o:ℤ))
    (hm : |((k*d:ℤ):ℝ)| *a<((Low G:ℝ)*B)^2)
    (he : Next a b p q) : Touch (base G) o (k*d) Q (p,q) := by
  refine ⟨?_,?_,?_,regular hp.1 hq.1 hm he⟩
  · have hh := he.one.trans ha
    unfold fst at hh
    simp only [base,mul_one]
    exact_mod_cast hh
  · have hh := he.two.trans ha
    unfold snd at hh
    simp only [base,mul_one]
    exact_mod_cast hh
  have hv (r) (hr : Stack k d R (Low G) G.top F S B T J Z 0 0 r) : r.a≤(G.top:ℤ) := by
    have ht := hr.2.2
    rw [Chunks] at ht
    rw [Lift.a,ht,mul_one]
    exact hr.1.n₁
  have h₁ := hp.1.toData.pa
  have h₂ := hq.1.toData.pa
  have hx := he.start
  have hb := (abs_nonneg _).trans hx
  rw [wedge hp.1.toData hq.1.toData,div_le_iff₀ (by positivity)] at hx
  have hz : (p.a:ℝ)*q.a≤(G.top:ℝ)^2 := by
    rw [sq]
    exact_mod_cast mul_le_mul (hv _ hp) (hv _ hq) h₂.le (by positivity)
  exact_mod_cast hx.trans ((mul_le_mul_of_nonneg_left hz hb).trans hc)

end
end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChiselFinal
section
open Finset
open scoped Classical
namespace ChenMoving.Box

namespace Chisel
open Lift Pin

noncomputable section

variable {k d R h j l : ℤ} {p q r : Lift} {z w : Lift × Lift} {g Y M D J A Q W H : ℕ}
variable {a b u v x y : ℝ} {U : Finset Lift} {V : Finset (Lift × Lift)}
variable {S T N B L F Z i l₁ : ℕ}
variable {P : ℕ} {f : Lift → ℤ}
variable {G : Grid} {o : Bool}

theorem view_inj (hp : Data k p) (hq : Data k q)
    (hs : p.s=q.s) (he : p.view 0=q.view 0) : p=q := by
  simp only [view,mul_zero,sub_zero,Ticket.mk.injEq,←hs] at he
  obtain ⟨hn,hv,ht,hc⟩ := he
  have hw := mul_left_cancel₀ hp.s.ne' hc
  have ha : p.a=q.a := by rw [Lift.a,Lift.a,hn,ht]
  have hd := hp.det.trans hq.det.symm
  rw [value,value,Lift.b,Lift.b,ha,hv,hs,hw] at hd
  exact Lift.ext hn hv ht hs hw (mul_left_cancel₀ hq.pa.ne' (sub_left_inj.mp hd))

theorem last (hk : 0<k) (hd : d≠0) (hr : 0<R) (ho : Allowed G o k d R D)
    (ha : a≤(Q:ℝ)*(G.K*G.R:ℤ))
    (hc : b*(G.top:ℝ)^2≤(Q:ℝ)*(G.R*radius (base G) o:ℤ))
    (hm : |((k*d:ℤ):ℝ)| *a<((Low G:ℝ)*B)^2) (ha' : 0<a) (hb' : 0<b) :
    MaxPairs k d R (Low G) G.top F S B T J Z 0 0 a b
      (gridCost (base G) o k d D (d.natAbs*J) Q) := by
  intro U hu
  let f (p : Lift × Lift) := (p.1.view 0,p.2.view 0)
  have hs (p) (hp : p∈U) : p.s=1 := (hu p hp).2.1
  have hi : Set.InjOn (fun p : Lift => p.view 0) (↑U) := by
    intro p hp q hq he
    exact view_inj (hu _ hp).1.toData (hu _ hq).1.toData
      ((hs _ hp).trans (hs _ hq).symm) he
  have hI : Set.InjOn f (↑(pairs U (place a b))) := by
    intro p hp q hq he
    obtain ⟨h₁,h₂,_⟩ := mem_pairs.mp hp
    obtain ⟨h₃,h₄,_⟩ := mem_pairs.mp hq
    exact Prod.ext (hi h₁ h₃ (Prod.mk.inj he).1) (hi h₂ h₄ (Prod.mk.inj he).2)
  have hl (p) (hp : p∈U) : |Ticket.tier d (p.view 0)| ≤ (↑(d.natAbs*J:ℕ):ℤ) := by
    apply Pin.tier_le (e:=p.view 0) (d:=d) (L:=J) (hu _ hp).1.toData.pa
    simp only [view,hs _ hp,one_mul,mul_zero,sub_zero]
    exact (hu _ hp).1.hj
  rw [←card_image_of_injOn hI]
  apply Pin.nearby_count (G:=base G) hk hd hr ho
  all_goals
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hq,he⟩ := mem_pairs.mp hw
    have h₁ := plain (hu _ hp)
    have h₂ := plain (hu _ hq)
  · exact ⟨⟨h₁.1.fits _,h₁.2.view hk _⟩,⟨h₂.1.fits _,h₂.2.view hk _⟩⟩
  · exact ⟨hl _ hp,hl _ hq⟩
  · obtain ⟨hx,hy,hz,_⟩ := contact (hu _ hp) (hu _ hq) ha hc hm (next_place ha' hb' he)
    simp only [base,hs _ hp,hs _ hq,mul_one] at hx hy
    refine ⟨by simpa only [f,view,base,mul_one] using hx,
      by simpa only [f,view,base,mul_one] using hy,?_⟩
    simpa only [f,view,Ticket.sep,Ticket.a,hs _ hp,hs _ hq,zero_mul,mul_zero,sub_zero,
      one_mul,cross,Lift.a,base,mul_one] using hz

end
end Chisel

end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmallRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
variable {ι : Type*} {s : Scale ι} {m n : ι → ℕ} {f : ι → ℝ} {a b : ℝ}

theorem Rate.log_le (hf : Rate s f a) :
    ∀ᶠ i in s.l,log (f i)≤(|a|+1)*log (s.X i) := by
  have hb : a< |a|+1 := by linarith only [le_abs_self a]
  filter_upwards [s.high,hf.lim.eventually (gt_mem_nhds hb)] with i hi hj
  exact ((div_lt_iff₀ (log_pos hi)).mp hj).le

theorem Rate.log_base (hf : Rate s f a) (hl : ∀ᶠ i in s.l,2≤f i) :
    Rate s (fun i => log (f i)) 0 := by
  apply (s.fixed (log_pos (by norm_num : (1:ℝ)<2))).squeeze
    (s.lograte.smul (by positivity : (0:ℝ)< |a|+1)) _ hf.log_le
  filter_upwards [hl] with i hi using log_le_log (by norm_num : (0:ℝ)<2) hi

theorem Count.log2 (hn : Count s n a) (c : ℕ) (hc : 0<c := by decide) :
    Count s (fun i => Nat.log 2 (n i)+c) 0 := by
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hq := s.lograte.smul (show (0:ℝ)<(|a|+1)/Real.log 2 by positivity)
  apply (s.c c hc).rate.squeeze
    ((hq.add (s.c c hc).rate).adjust (max_self 0))
  · exact Eventually.of_forall (fun i => Nat.cast_le.mpr (Nat.le_add_left _ _))
  filter_upwards [hn.pos,hn.rate.log_le] with i hi h
  rw [Nat.cast_add]
  apply add_le_add_left
  rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
  have ht := Nat.pow_log_le_self 2 hi.ne'
  have he := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^(Nat.log 2 (n i)))
    (show (2:ℝ)^(Nat.log 2 (n i))≤n i by exact_mod_cast ht)
  rw [Real.log_pow] at he
  exact he.trans h

theorem Count.harmonic (hn : Count s n a) :
    Rate s (fun i => (harmonic (n i):ℝ)) 0 := by
  apply (s.fixed (Real.log_pos (by norm_num : (1:ℝ)<2))).squeeze
    (((s.fixed (show (0:ℝ)<1 by norm_num)).add
      (s.lograte.smul (show (0:ℝ)< |a|+1 by positivity))).adjust (max_self 0))
  · filter_upwards [hn.pos] with i hi
    have hu : (2:ℝ)≤(n i:ℝ)+1 := by exact_mod_cast (show 2≤n i+1 by omega)
    exact (log_le_log (by norm_num) hu).trans (by simpa using log_add_one_le_harmonic (n i))
  · filter_upwards [hn.rate.log_le] with i h
    exact (harmonic_le_one_add_log _).trans (add_le_add le_rfl h)

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Correlate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box
variable {α β : Type*} [DecidableEq β] {U : Finset α} {V : Finset β}

def pairTerm (z : α → ℂ) (p : α × α) := z p.1 * conj (z p.2)

def groups (U : Finset α) (V : Finset β) (f : α → β) (z : α → ℂ) :=
  ∑ y∈V,‖∑ x∈U.filter (f · = y),z x‖^2

theorem group_eq {f : α → β} (hf : ∀ x∈U,f x∈V) (z : α → ℂ) :
    (groups U V f z:ℂ) = ∑ p∈pairs U f,pairTerm z p := by
  have fre (p) (hp : p∈pairs U f) := hf _ (mem_pairs.mp hp).1
  rw [←sum_fiberwise_of_maps_to (g:=fun p => f p.1) fre,groups,Complex.ofReal_sum]
  refine sum_congr rfl fun y _ => ?_
  have hi : (pairs U f).filter (fun p => f p.1=y) =
      (U.filter (f · = y)) ×ˢ (U.filter (f · = y)) := by
    ext p
    simp only [mem_pairs,mem_product,mem_filter]
    grind
  rw [hi,sum_product,Complex.ofReal_pow,←Complex.mul_conj',map_sum,sum_mul]
  exact sum_congr rfl fun x _ => mul_sum _ _ _

theorem group_cauchy {f : α → β} (hf : ∀ x∈U,f x∈V)
    (z : α → ℂ) (w : β → ℂ) (hw : ∀ y∈V,‖w y‖≤1) :
    ‖∑ x∈U,w (f x)*z x‖^2 ≤ (V.card:ℝ)*groups U V f z := by
  rw [←sum_fiberwise_of_maps_to hf]
  unfold groups
  refine le_trans ?_ (sq_sum_le_card_mul_sum_sq ..)
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro y hy
  simp_rw [show (∑ x∈U.filter (f · = y),w (f x)*z x) =
    w y*(∑ x∈U.filter (f · = y),z x) from by
      rw [mul_sum]; exact sum_congr rfl fun _ hx => by rw [(mem_filter.mp hx).2]]
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw y hy)

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.OffSplit
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box
variable {α β : Type*} {U : Finset α} {V : Finset β}

def off (U : Finset α) (f : α → β) (g : α → ℕ) :=
  (pairs U f).filter (fun p => g p.1 < g p.2)

theorem mem_off {p : α × α} {f : α → β} {g : α → ℕ} :
    p∈off U f g ↔ p.1∈U ∧ p.2∈U ∧ f p.1=f p.2 ∧ g p.1<g p.2 := by
  simp only [off,mem_filter,mem_pairs,and_assoc]

theorem split_pairs (U : Finset α) (f : α → β) (g : α → ℕ) (z : α → ℂ) :
    (∑ p∈pairs U f,pairTerm z p) =
      (∑ p∈pairs U (fun x => (f x,g x)),pairTerm z p) +
      (∑ p∈off U f g,pairTerm z p) + conj (∑ p∈off U f g,pairTerm z p) := by
  let T := (pairs U f).filter fun p => ¬g p.2 < g p.1
  have he := sum_filter_add_sum_filter_not (pairs U f)
    (fun p => ¬g p.2 < g p.1) (pairTerm z)
  have ht : (T.filter fun p => g p.1=g p.2)=pairs U (fun x => (f x,g x)) := by
    ext p
    simp only [T,mem_filter,mem_pairs,Prod.mk.injEq]
    grind
  have hs : (T.filter fun p => ¬g p.1=g p.2)=off U f g := by
    ext p
    simp only [T,mem_filter,mem_pairs,mem_off]
    grind
  have hu := sum_filter_add_sum_filter_not T (fun p => g p.1=g p.2) (pairTerm z)
  rw [ht,hs] at hu
  rw [hu,←he,map_sum]
  refine congrArg (fun r => (∑ p∈T,pairTerm z p) + r) ?_
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro p hp
    simp only [mem_filter,mem_pairs,not_not] at hp
    exact mem_off.mpr ⟨hp.1.2.1,hp.1.1,hp.1.2.2.symm,hp.2⟩
  · intro p hp
    obtain ⟨a,b,c,d⟩ := mem_off.mp hp
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨b,a,c.symm⟩,not_not.mpr d⟩
  · intro p _
    simp [pairTerm,mul_comm]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Diagonal
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box
variable {α β : Type*} [DecidableEq β] {U : Finset α} {V : Finset β}
  {f : α → β} {D : ℕ}

theorem groups_small (z : α → ℂ) (hf : ∀ x∈U,f x∈V)
    (hd : ∀ y∈V,(U.filter (f · = y)).card ≤ D) :
    groups U V f z ≤ (D:ℝ)*(∑ x∈U,‖z x‖^2) := by
  rw [←sum_fiberwise_of_maps_to hf,mul_sum]
  apply sum_le_sum
  intro y hy
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  apply (sq_sum_le_card_mul_sum_sq ..).trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd y hy)) (by positivity)

theorem diag_cost (z : α → ℂ)
    (hd : ∀ y,(U.filter (f · = y)).card ≤ D) :
    ‖∑ p∈pairs U f,pairTerm z p‖≤(D:ℝ)*(∑ x∈U,‖z x‖^2) := by
  have hf (x) (hu : x∈U) := mem_image_of_mem f hu
  rw [←group_eq hf,Complex.norm_real,Real.norm_of_nonneg (by unfold groups; positivity)]
  exact groups_small z hf (fun y _ => hd y)

theorem bilinear {g : α → ℕ} (hf : ∀ x∈U,f x∈V)
    (z : α → ℂ) (w : β → ℂ) (hw : ∀ y∈V,‖w y‖≤1)
    (hd : ∀ y,(U.filter (fun x => (f x,g x)=y)).card ≤ D) :
    ‖∑ x∈U,w (f x)*z x‖^2 ≤ (V.card:ℝ)*
      (D*(∑ x∈U,‖z x‖^2)+2*‖∑ p∈off U f g,pairTerm z p‖) := by
  apply (group_cauchy hf z w hw).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn : 0≤groups U V f z := by unfold groups;positivity
  rw [←Real.norm_of_nonneg hn,←Complex.norm_real,group_eq hf,split_pairs U f g z]
  refine (norm_add_le _ _).trans ?_
  rw [RCLike.norm_conj]
  linarith only [norm_add_le (∑ p∈pairs U (fun x => (f x,g x)),pairTerm z p)
    (∑ p∈off U f g,pairTerm z p),diag_cost (f:=fun x => (f x,g x)) z hd]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.HarmonicPhase
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

def wave (m : ℤ) (x : ℝ) := Complex.exp (((m:ℂ)*Complex.I) * (x:ℂ))

def poly (F : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) := ∑ m∈F,a m * wave m x

theorem wave_unit (m : ℤ) (x : ℝ) : ‖wave m x‖=1 := by
  rw [wave,show (m:ℂ)*Complex.I*x=(((m:ℝ)*x:ℝ):ℂ)*Complex.I by push_cast;ring]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem wave_zero (m : ℤ) : wave m 0=1 := by simp [wave]

theorem wave_add (m : ℤ) (x y : ℝ) : wave m (x+y)=wave m x * wave m y := by
  simp only [wave,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem wave_sub (m : ℤ) (x y : ℝ) : wave m (x-y)=wave m x * conj (wave m y) := by
  simp only [wave,←Complex.exp_conj,←Complex.exp_add,map_mul,Complex.conj_ofReal,map_intCast,
    Complex.conj_I,Complex.ofReal_sub]
  congr 1
  ring

theorem wave_diff (m n : ℤ) (x : ℝ) : wave m x * conj (wave n x) = wave (m-n) x := by
  simp only [wave,←Complex.exp_conj,←Complex.exp_add,map_mul,Complex.conj_ofReal,map_intCast,
    Complex.conj_I,Int.cast_sub]
  congr 1
  ring

theorem wave_cont (m : ℤ) : Continuous (wave m) := by unfold wave;fun_prop

theorem poly_cont (F : Finset ℤ) (a : ℤ → ℂ) : Continuous (poly F a) := by
  unfold poly wave;fun_prop

theorem wave_avg (m : ℤ) :
    (∫ x in (0:ℝ)..2*π,wave m x) = if m=0 then ↑(2*π:ℝ) else 0 := by
  by_cases hm : m=0
  · simp [hm,wave]
  rw [if_neg hm]
  unfold wave
  rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero)]
  rw [show ((m:ℂ)*Complex.I)*↑(2*π:ℝ) = m*(2*Real.pi*Complex.I:ℂ) by push_cast;ring,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

theorem wave_pair (m n : ℤ) (x y t : ℝ) :
    wave m (t+x) * conj (wave n (t+y)) =
      wave m x * conj (wave n y) * wave (m-n) t := by
  rw [wave_add,wave_add,map_mul,←wave_diff]
  ring

theorem eval_pair (z : ℂ) : z * conj z = (↑(‖z‖^2):ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ScaleLog
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Real
variable {x y B h : ℝ}

theorem log_slope (hx : 0<x) (hy : 0<y) : x*(log y-log x) ≤ y-x := by
  rw [←log_div hy.ne' hx.ne']
  have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at hu
  exact hu

theorem diff_log (hx : 0<x) (hy : 0<y) (hX : x≤B) (hY : y≤B)
    (hw : |log x-log y|≤h) : |x-y|≤B*h := by
  have hh := (abs_nonneg _).trans hw
  rw [abs_le] at *
  constructor
  · have ho := mul_le_mul_of_nonneg_left hw.1 hy.le
    linarith only [ho,log_slope hy hx,mul_le_mul_of_nonneg_right hY hh]
  · have ho := mul_le_mul_of_nonneg_left hw.2 hx.le
    linarith only [ho,log_slope hx hy,mul_le_mul_of_nonneg_right hX hh]

theorem log_diff (hx : 0<x) (hy : 0<y) (hX : 1≤B*x) (hY : 1≤B*y)
    (hw : |x-y|≤h) : |log x-log y|≤B*h := by
  have hh := (abs_nonneg _).trans hw
  rw [abs_le] at *
  constructor
  · apply le_of_mul_le_mul_left _ hx
    linarith only [hw.1,log_slope hx hy,mul_le_mul_of_nonneg_right hX hh]
  · apply le_of_mul_le_mul_left _ hy
    linarith only [hw.2,log_slope hy hx,mul_le_mul_of_nonneg_right hY hh]

theorem log_scale (hx : 0<x) (hy : 0<y) (hX : x≤B) (hY : y≤B)
    {c : ℝ} (hc : 0<c) (hw : |log (x/c)-log (y/c)|≤h) :
    |x-y|≤B*h := by
  rw [log_div hx.ne' hc.ne',log_div hy.ne' hc.ne',sub_sub_sub_cancel_right] at hw
  exact diff_log hx hy hX hY hw

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.HarmonicPairs
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

def corr (F : Finset ℤ) (a : ℤ → ℂ) :=
  poly F (fun m => (↑(‖a m‖^2):ℂ))

def mass (F : Finset ℤ) (a : ℤ → ℂ) := ∑ m∈F, ‖a m‖^2

theorem corr_cont (F : Finset ℤ) (a : ℤ → ℂ) : Continuous (corr F a) :=
  poly_cont _ _

theorem expand (F : Finset ℤ) (a : ℤ → ℂ) (x y t : ℝ) :
    poly F a (t+x) * conj (poly F a (t+y)) =
      ∑ m∈F,∑ n∈F, (a m * conj (a n) * (wave m x * conj (wave n y))) * wave (m-n) t := by
  rw [poly,poly,map_sum,sum_mul]
  refine sum_congr rfl (fun m _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun n _ => ?_)
  rw [map_mul,mul_assoc (a m * conj (a n)),←wave_pair]
  ring

theorem pair_avg (F : Finset ℤ) (a : ℤ → ℂ) (x y : ℝ) :
    (∫ t in (0:ℝ)..2*π,poly F a (t+x) * conj (poly F a (t+y))) =
      ↑(2*π:ℝ) * corr F a (x-y) := by
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum]
  · rw [corr,poly,mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul,wave_avg,sub_eq_zero]
      rw [sum_eq_single_of_mem m hm]
      · rw [ite_eq_left rfl,eval_pair,←wave_sub]
        ring
      · intro b _ hb
        simp [hb.symm]
    · exact fun _ _ => Continuous.intervalIntegrable (by unfold wave;fun_prop) _ _
  · exact fun _ _ => Continuous.intervalIntegrable (by unfold wave;fun_prop) _ _

@[simp] theorem corr_zero (F : Finset ℤ) (a : ℤ → ℂ) : corr F a 0 = ↑(mass F a) := by
  simp [corr,poly,mass]

theorem conj_corr (F : Finset ℤ) (a : ℤ → ℂ) (x y : ℝ) :
    conj (corr F a (x-y)) = corr F a (y-x) := by
  simp only [corr,poly,map_sum,wave_sub,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem abs_corr (F : Finset ℤ) (a : ℤ → ℂ) (x y : ℝ) :
    ‖corr F a (x-y)‖ = ‖corr F a (y-x)‖ := by
  rw [←conj_corr,RCLike.norm_conj]

theorem parseval (F : Finset ℤ) (a : ℤ → ℂ) :
    (∫ t in (0:ℝ)..2*π, ‖poly F a t‖^2) = 2*π * mass F a := by
  apply Complex.ofReal_injective
  have h := pair_avg F a 0 0
  simp only [add_zero,sub_zero,corr_zero,eval_pair,intervalIntegral.integral_ofReal] at h
  rw [Complex.ofReal_mul (2*π)]
  exact h

theorem corr_avg (F : Finset ℤ) (a : ℤ → ℂ) :
    (∫ t in (0:ℝ)..2*π, ‖corr F a t‖^2) = 2*π * ∑ m∈F,(‖a m‖^2)^2 := by
  rw [corr,parseval,mass]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.DoubleHarmonic
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

def term (F : Finset ℤ) (a b : ℤ → ℂ) (x u v : ℝ) : ℂ :=
  poly F a (u+x)*conj (poly F b (v+x))

def foldSum (F : Finset ℤ) (a b : ℤ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ)
    (x : ℕ → ℝ) (u v : ℝ) : ℂ :=
  ∑ j∈S,c j * term F a b (x j) u v

def kernel (F : Finset ℤ) (a b : ℤ → ℂ) (x y : ℝ) : ℝ :=
  (‖corr F a (x-y)‖^2+‖corr F b (x-y)‖^2)/2

theorem term_pair (F : Finset ℤ) (a b : ℤ → ℂ) (x y : ℝ) (c d : ℂ) :
    (∫ u in (0:ℝ)..2*π,∫ v in (0:ℝ)..2*π,
      (c*term F a b x u v) * conj (d*term F a b y u v)) =
        c * conj d * ((↑(2*π:ℝ):ℂ)^2 * (corr F a (x-y) * corr F b (y-x))) := by
  have h (u v : ℝ) :
      (c*term F a b x u v) * conj (d*term F a b y u v) =
      (c*conj d * (poly F a (u+x)*conj (poly F a (u+y)))) *
        (poly F b (v+y)*conj (poly F b (v+x))) := by
    simp only [term,map_mul,starRingEnd_self_apply]
    ring
  simp_rw [h,intervalIntegral.integral_const_mul,pair_avg]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,pair_avg]
  ring

theorem pair_norm (F : Finset ℤ) (a b : ℤ → ℂ) (x y : ℝ) {c d : ℂ}
    (hc : ‖c‖≤1) (hd : ‖d‖≤1) :
    ‖∫ u in (0:ℝ)..2*π,∫ v in (0:ℝ)..2*π,
      (c*term F a b x u v) * conj (d*term F a b y u v)‖ ≤
      (2*π)^2 * kernel F a b x y := by
  rw [term_pair,norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,RCLike.norm_conj,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*π),abs_corr F b y x]
  have h₁ := (mul_le_mul hc hd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  apply le_trans (mul_le_of_le_one_left (by positivity) h₁)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold kernel
  nlinarith only [sq_nonneg (‖corr F a (x-y)‖-‖corr F b (x-y)‖)]

theorem term_cont (F : Finset ℤ) (a b : ℤ → ℂ) (x y : ℝ) (c d : ℂ) :
    Continuous (fun u => ∫ v in (0:ℝ)..2*π,
      (c*term F a b x u v) * conj (d*term F a b y u v)) := by
  have h (u v : ℝ) :
      (c*term F a b x u v) * conj (d*term F a b y u v) =
      (c*conj d * (poly F a (u+x)*conj (poly F a (u+y)))) *
        (poly F b (v+y)*conj (poly F b (v+x))) := by
    simp only [term,map_mul,starRingEnd_self_apply]
    ring
  simp_rw [h,intervalIntegral.integral_const_mul,pair_avg]
  exact (continuous_const.mul (((poly_cont F a).comp (continuous_id.add continuous_const)).mul
    (((poly_cont F a).comp (continuous_id.add continuous_const)).star))).mul continuous_const

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.IntegratedFold
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

theorem term_cont_right (F : Finset ℤ) (a b : ℤ → ℂ) (x u : ℝ) :
    Continuous (fun v => term F a b x u v) :=
  continuous_const.mul (((poly_cont F b).comp (continuous_id.add continuous_const)).star)

theorem double_sum {ι : Type*} (S : Finset ι) (D : ι → ℝ → ℝ → ℂ)
    (hr : ∀ i∈S,∀ u,Continuous (D i u))
    (hl : ∀ i∈S,Continuous (fun u => ∫ v in (0:ℝ)..2*π,D i u v)) :
    (∫ u in (0:ℝ)..2*π,∫ v in (0:ℝ)..2*π,∑ i∈S,D i u v) =
      ∑ i∈S,∫ u in (0:ℝ)..2*π,∫ v in (0:ℝ)..2*π,D i u v := by
  have h (u : ℝ) : (∫ v in (0:ℝ)..2*π,∑ i∈S,D i u v) =
      ∑ i∈S,∫ v in (0:ℝ)..2*π,D i u v :=
    intervalIntegral.integral_finsetSum (fun i hi => (hr i hi u).intervalIntegrable ..)
  simp_rw [h]
  exact intervalIntegral.integral_finsetSum (fun i hi => (hl i hi).intervalIntegrable ..)

def total (F : Finset ℤ) (a b : ℤ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (x : ℕ → ℝ) :=
  ∫ u in (0:ℝ)..2*π,∫ v in (0:ℝ)..2*π, ‖foldSum F a b S c x u v‖^2

theorem total_le (F : Finset ℤ) (a b : ℤ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ)
    (x : ℕ → ℝ) (hc : ∀ j∈S,‖c j‖≤1) :
    total F a b S c x ≤ (2*π)^2 * ∑ p∈(S ×ˢ S), kernel F a b (x p.1) (x p.2) := by
  let D (p : ℕ×ℕ) (u v : ℝ) :=
    (c p.1*term F a b (x p.1) u v) * conj (c p.2*term F a b (x p.2) u v)
  have he (u v) : (↑(‖foldSum F a b S c x u v‖^2):ℂ) = ∑ p∈(S ×ˢ S),D p u v := by
    rw [←eval_pair,foldSum,map_sum,sum_mul,sum_product]
    exact sum_congr rfl fun _ _ => mul_sum .. 
  have hr (p : ℕ×ℕ) (_ : p∈S ×ˢ S) (u : ℝ) : Continuous (D p u) :=
    (continuous_const.mul (term_cont_right F a b (x p.1) u)).mul
      ((continuous_const.mul (term_cont_right F a b (x p.2) u)).star)
  have hl (p : ℕ×ℕ) (_ : p∈S ×ˢ S) : Continuous (fun u => ∫ v in (0:ℝ)..2*π,D p u v) :=
    term_cont .. 
  apply le_trans (le_abs_self _) 
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  unfold total
  simp_rw [←intervalIntegral.integral_ofReal,he]
  rw [double_sum _ D hr hl,mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro p hp
  exact pair_norm F a b (x p.1) (x p.2) (hc _ (mem_product.mp hp).1) (hc _ (mem_product.mp hp).2)

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LogMove
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

def move (z : ℝ) (j : ℕ) := Real.log (1+z*j)
def speed (i j : ℕ) (z : ℝ) := ((j:ℝ)-i) / ((1+z*j)*(1+z*i))

theorem move_cont {Z : ℝ} (hZ : 0≤Z) (j : ℕ) :
    ContinuousOn (fun z => move z j) (Set.uIcc 0 Z) := by
  rw [Set.uIcc_of_le hZ]
  exact ContinuousOn.log (by fun_prop) (fun z hz => ne_of_gt
    (by have := hz.1;positivity : 0<1+z*j))

theorem move_deriv {i j : ℕ} {z : ℝ} (hz : 0≤z) :
    HasDerivAt (fun z => move z j-move z i) (speed i j z) z := by
  have h (k : ℕ) : HasDerivAt (fun t => move t k) ((k:ℝ)/(1+z*k)) z := by
    have hx : HasDerivAt (fun t : ℝ => 1+t*k) (k:ℝ) z := by
      simpa using (((hasDerivAt_id' z).mul_const (k:ℝ)).const_add 1)
    exact hx.log (by positivity)
  convert (h j).sub (h i) using 1
  unfold speed
  field_simp
  ring

theorem speed_cont {Z : ℝ} (hZ : 0≤Z) (i j : ℕ) :
    ContinuousOn (speed i j) (Set.uIcc 0 Z) := by
  rw [Set.uIcc_of_le hZ]
  have hc (q : ℕ) : Continuous (fun t : ℝ => 1+t*q) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hn (z : ℝ) (hz : z∈Set.Icc 0 Z) : (1+z*j)*(1+z*i)≠0 := by
    have := hz.1
    positivity
  exact (continuousOn_const (c:=((j:ℝ)-i))).div ((hc j).mul (hc i)).continuousOn hn

theorem speed_lower {i j : ℕ} {z : ℝ} (hz : 0≤z) (hij : i<j) (ht : z*j≤1) :
    (j:ℝ)-i ≤ speed i j z * 4 := by
  have h₁ : 0≤(j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hij.le)
  have h₂ := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij.le) hz).trans ht
  unfold speed
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ h₁
  exact (mul_le_mul (by linarith : 1+z*j≤2) (by linarith : 1+z*i≤2)
    (by positivity) (by norm_num)).trans_eq (by norm_num)

theorem move_limit {i j : ℕ} {Z : ℝ} (hZ : 0≤Z) (hij : i<j) (ht : Z*j≤1) :
    0 ≤ move Z j-move Z i ∧ move Z j-move Z i≤2*π := by
  have h₀ : 0≤Real.log (1+Z*i) := Real.log_nonneg (by linarith [mul_nonneg hZ (Nat.cast_nonneg (α:=ℝ) i)])
  have hm := Real.log_le_log (by positivity : 0<1+Z*i)
    (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij.le) hZ) 1)
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0<1+Z*j)
  unfold move
  exact ⟨sub_nonneg.mpr hm,by linarith only [ht,h₀,hl,Real.pi_gt_three]⟩

@[simp] theorem move_zero (j : ℕ) : move 0 j = 0 := by simp [move]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Growth
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

def fourth (F : Finset ℤ) (a : ℤ → ℂ) := ∑ m∈F,(‖a m‖^2)^2

theorem fourth_small {F : Finset ℤ} {a : ℤ → ℂ} {A L : ℝ}
    (h : mass F a ≤ A) (ha : ∀ n∈F,‖a n‖≤L) :
    fourth F a ≤ L^2*A := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg L))
  unfold fourth mass
  rw [mul_sum]
  exact sum_le_sum fun m hm => by
    rw [sq (‖a m‖^2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha m hm) 2) (sq_nonneg _)

theorem corr_integral (F : Finset ℤ) (a : ℤ → ℂ) {i j : ℕ} {Z : ℝ}
    (hZ : 0≤Z) (hij : i<j) (ht : Z*j≤1) :
    (∫ z in (0:ℝ)..Z, ‖corr F a (move z j-move z i)‖^2) ≤
      4*(2*π * fourth F a) / ((j:ℝ)-i) := by
  let L (t : ℝ) := ‖corr F a t‖^2
  let f (z : ℝ) := move z j-move z i
  have hL : Continuous L := (corr_cont F a).norm.pow _
  have hf : ContinuousOn f (Set.uIcc 0 Z) := (move_cont hZ j).sub (move_cont hZ i)
  have hD (z : ℝ) (hz : z∈Set.uIcc 0 Z) : HasDerivAt f (speed i j z) z :=
    move_deriv (by rw [Set.uIcc_of_le hZ] at hz;exact hz.1)
  have hc : ContinuousOn (L ∘ f) (Set.uIcc 0 Z) := hL.comp_continuousOn hf
  have h₁ := speed_cont hZ i j
  have hz₀ : f 0=0 := by simp [f]
  have he := intervalIntegral.integral_comp_mul_deriv hD h₁ hL
  rw [hz₀] at he
  obtain ⟨hl,hu⟩ := move_limit hZ hij ht
  have hb : (∫ z in (0:ℝ)..Z,(L ∘ f) z * speed i j z) ≤ 2*π * fourth F a := by
    rw [he]
    exact (intervalIntegral.integral_mono_interval le_rfl hl hu
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (hL.intervalIntegrable ..)).trans_eq (corr_avg F a)
  rw [le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hij))]
  change (∫ z in (0:ℝ)..Z,(L ∘ f) z) * _ ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤4))
  rw [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hZ
    ((hc.mul continuousOn_const).intervalIntegrable)
    ((continuousOn_const.mul (hc.mul h₁)).intervalIntegrable) ?_
  intro z hz
  have hh := speed_lower hz.1 hij
    ((mul_le_mul_of_nonneg_right hz.2 (Nat.cast_nonneg j)).trans ht)
  exact (mul_le_mul_of_nonneg_left hh (show 0≤(L ∘ f) z from sq_nonneg _)).trans_eq (by ring)

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GapFunction
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

def sep (i j : ℕ) := (((j-i:ℕ):ℝ))⁻¹ + (((i-j:ℕ):ℝ))⁻¹
def diag (i j : ℕ) : ℝ := if i=j then 1 else 0

theorem sep_comm (i j : ℕ) : sep i j=sep j i := add_comm .. 
theorem diag_comm (i j : ℕ) : diag i j=diag j i := by simp [diag,eq_comm]

theorem corr_integrable (F : Finset ℤ) (a : ℤ → ℂ) {Z : ℝ}
    (hZ : 0≤Z) (j i : ℕ) :
    IntervalIntegrable (fun z => ‖corr F a (move z j-move z i)‖^2) volume 0 Z :=
  (((corr_cont F a).comp_continuousOn
    ((move_cont hZ j).sub (move_cont hZ i))).norm.pow 2).intervalIntegrable

theorem corr_range {F : Finset ℤ} {a : ℤ → ℂ} {A L Z : ℝ}
    (hZ : 0≤Z) {i j : ℕ} (hi : Z*i≤1) (hj : Z*j≤1)
    (h : mass F a≤A) (ha : ∀ n∈F,‖a n‖≤L) :
    (∫ z in (0:ℝ)..Z, ‖corr F a (move z j-move z i)‖^2) ≤
      diag i j*(Z*A^2) + (4*(2*π * (L^2*A))) * sep i j := by
  have hd (p q : ℕ) (hpq : p<q) (hq : Z*q≤1) :
      (∫ z in (0:ℝ)..Z, ‖corr F a (move z q-move z p)‖^2) ≤
        diag p q*(Z*A^2) + (4*(2*π * (L^2*A))) * sep p q := by
    apply (corr_integral F a hZ hpq hq).trans
    rw [diag,ite_eq_right hpq.ne,zero_mul,zero_add,sep,Nat.sub_eq_zero_of_le hpq.le,
      Nat.cast_zero,inv_zero,add_zero,Nat.cast_sub hpq.le,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (fourth_small h ha) (by positivity)) (by norm_num))
      (sub_nonneg.mpr (by exact_mod_cast hpq.le))
  rcases lt_trichotomy i j with h₁|rfl|h₁
  · exact hd i j h₁ hj
  · have h₀ : 0 ≤ mass F a := by unfold mass;positivity
    simp only [sub_self,corr_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,diag,ite_true,one_mul,
      sep,Nat.sub_self,Nat.cast_zero,inv_zero,add_zero,mul_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h 2) hZ
  · simp_rw [abs_corr F a (move _ j) (move _ i),diag_comm i j,sep_comm i j]
    exact hd j i h₁ hi

theorem kernel_bound {F : Finset ℤ} {a b : ℤ → ℂ} {A L Z : ℝ}
    (hZ : 0≤Z) {i j : ℕ} (hi : Z*i≤1) (hj : Z*j≤1)
    (h₁ : mass F a≤A) (h₂ : mass F b≤A)
    (ha : ∀ n∈F,‖a n‖≤L) (hb : ∀ n∈F,‖b n‖≤L) :
    (∫ z in (0:ℝ)..Z,kernel F a b (move z j) (move z i)) ≤
      diag i j*(Z*A^2) + (4*(2*π * (L^2*A))) * sep i j := by
  unfold kernel
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    (corr_integrable F a hZ j i) (corr_integrable F b hZ j i)]
  linarith only [corr_range hZ hi hj h₁ ha,corr_range hZ hi hj h₂ hb]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GapSum
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

theorem gap_row {J : ℕ} {S : Finset ℕ} (h : ∀ j∈S,j≤J) (i : ℕ) :
    (∑ j∈S,(((j-i:ℕ):ℝ))⁻¹) ≤ (harmonic J:ℝ) := by
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  let V := S.filter (i < ·)
  have he : (∑ j∈S,(((j-i:ℕ):ℝ))⁻¹) = ∑ j∈V,(((j-i:ℕ):ℝ))⁻¹ := by
    apply (sum_subset (filter_subset ..) ?_).symm
    intro j hj hv
    have hh : j ≤ i := le_of_not_gt (fun h => hv (mem_filter.mpr ⟨hj,h⟩))
    simp [Nat.sub_eq_zero_of_le hh]
  have hi : Set.InjOn (fun j : ℕ => j-i) (↑V) := by
    intro x hx y hy e
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    change x-i=y-i at e
    omega
  have hv : V.image (fun j : ℕ => j-i) ⊆ Icc 1 J := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    obtain ⟨ht,hi⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨by omega,(Nat.sub_le t i).trans (h t ht)⟩
  rw [he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun m : ℕ => (m:ℝ)⁻¹) hv
    (fun _ _ _ => by positivity))
  rw [sum_image hi]

theorem sep_total {J : ℕ} {S : Finset ℕ} (h : ∀ j∈S,j≤J) :
    (∑ p ∈ S ×ˢ S,sep p.2 p.1) ≤ 2*S.card*(harmonic J:ℝ) := by
  have hx := sum_le_sum (s:=S) (fun i _ => gap_row h i)
  rw [sum_const,nsmul_eq_mul] at hx
  rw [sum_product]
  simp only [sep,sum_add_distrib]
  rw [sum_comm (f:=fun i j : ℕ => ((↑(i-j:ℕ):ℝ))⁻¹)]
  exact (add_le_add hx hx).trans_eq (by ring)

theorem diag_total (S : Finset ℕ) :
    (∑ p ∈ S ×ˢ S,diag p.2 p.1) = (S.card:ℝ) := by
  rw [sum_product]
  simp [diag]

end ChenMoving.Mellin
end
end
