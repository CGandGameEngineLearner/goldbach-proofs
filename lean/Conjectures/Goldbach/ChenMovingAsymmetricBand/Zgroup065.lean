import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup064
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup035
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup036

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughSparse
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Cut
namespace Rough
open Mellin

variable {B z n m p r d l t : ℕ} {f : ℕ → ℂ}
variable {M L : ℝ} {c : Chart}

theorem ceiling {F : Finset ℤ} {a : ℤ → ℂ}
    (hn : 0<c.N) (hm : 0<M)
    (hb : band F (Rect.mesh c.N)) (hw : Budget F 4 c.P a) (n : ℕ) :
    ‖Mellin.test F a c.Y n‖≤4/M+5*(c.N:ℝ)*M := by
  obtain ⟨S,hs,ht,hl⟩ := Kernel.peel hm hw.1
  unfold Mellin.test poly
  apply le_trans (norm_sum_le ..)
  simp only [norm_mul,wave_unit,mul_one]
  rw [←sum_sdiff hs]
  refine add_le_add hl ?_
  have he : (S.card:ℝ) ≤ 5*c.N := by exact_mod_cast (card_le_card hs).trans (Prime.band_card hn hb)
  apply le_trans (sum_le_card_nsmul S _ M ht.max)
  rw [nsmul_eq_mul]
  gcongr

theorem sparse_sum (hc : c.Sound) (hs : c.σ=false) (hn : 0<c.N) (hm : 0<M)
    (hz : 0<z) (hl : 0≤L) (h : ∀ n∈Ioc l t, ‖f n‖≤L)
    (hq : ∀ n∈Ioc l t, f n≠0 → quiet z n ∧ ¬Squarefree n) :
    c.Has (((t/z:ℕ):ℝ)*(L*(((tau (t+2):ℝ)*2)*(4/M+5*(c.N:ℝ)*M)))) (weight l t f) := by
  intro F a hb ha
  let V := (Ioc l t).filter (fun n => quiet z n ∧ ¬Squarefree n)
  have hV : V.card≤t/z :=
    le_trans (card_le_card (filter_subset_filter _ (show Ioc l t⊆Icc 1 t from fun n hn =>
      mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩)))
      (rough_square_loss t z hz)
  have he : weight l t f (c.term F a) = ∑ n∈V,f n*c.term F a n := by
    symm
    refine sum_subset (filter_subset _ _) fun n hn hh => ?_
    have : f n=0 := by by_contra h; exact hh (mem_filter.mpr ⟨hn,hq _ hn h⟩)
    rw [this,zero_mul]
  rw [he]
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hV) (by positivity))
  rw [←nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro n hh
  have hi := (mem_filter.mp hh).1
  rw [term,norm_mul,norm_mul]
  exact mul_le_mul (h n hi) (mul_le_mul (cap hc hs (mem_Ioc.mp hi).2)
    (ceiling hn hm hb ha n) (norm_nonneg _) (by positivity)) (by positivity) hl

variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u β γ : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t X B Z : ι → ℕ}

theorem sparse (ht : Window s X l t) (hc : Live s c false d u) (hz : Count s Z β)
    (hb : 1/6<β) (he : β<1) (hw : SizeOn s t w)
    (hq : ∀ᶠ i in s.l,∀ n∈Ioc (l i) (t i), w i n≠0 → quiet (Z i) n ∧ ¬Squarefree n) :
    Power s c fun i => weight (l i) (t i) (w i) := by
  obtain ⟨L,hL,h₀⟩ := hw
  have hm := s.rpower (-(1/6))
  have hv := (hc.freq.rate.smul (by norm_num : (0:ℝ)<5)).mul hm
  have hl := (((s.fixed (by norm_num : (0:ℝ)<4)).div hm).add hv).adjust
    (show max (0- -(1/6:ℝ)) (1/3+ -(1/6)) = 1/6 by norm_num)
  have h₁ := ((ht.ends.2.add (s.c 2)).tau_rate.rate.mul (s.fixed (by norm_num : (0:ℝ)<2)))
  have h₂ := (ht.ends.2.div hz he).rate.mul (hL.mul (h₁.mul hl))
  refine ⟨_,_,by linarith,h₂,?_⟩
  filter_upwards [hc.sound,hc.freq.pos,hm.pos,hz.pos,hL.pos,h₀,hq] with i hi hn hm hz hl h₀ hq
  exact sparse_sum hi (hc.sign i) hn hm hz hl.le (fun m h => h₀ m (mem_Icc.mpr
    ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩)) hq

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughStock
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Cut
namespace Rough
open Mellin


open StepWindowRawPrimeAssembly
variable {B z n m l t X U k : ℕ} {p : Fin k → ℕ}


def stock (k z U X : ℕ) :=
  rawNat (z+1) X (fun _ : Fin k => ((z+1:ℕ):ℝ)) (fun _ => (U:ℝ)+1)
def mult (k z U X n : ℕ) := (atProduct (stock k z U X) n).card

theorem stock_mem : p∈stock k z U X ↔
    ∀ i,(p i).Prime ∧ z<p i ∧ p i≤X ∧ p i≤U := by
  have hu (i : Fin k) : (p i:ℝ)<(U:ℝ)+1 ↔ p i≤U := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,Nat.cast_lt];omega
  simp only [stock,rawNat_mem,Set.mem_Ico,Nat.cast_le,hu]
  exact ⟨fun h i => ⟨(h i).1,(h i).2.1,(h i).2.2.1,(h i).2.2.2.2⟩,
    fun h i => ⟨(h i).1,(h i).2.1,(h i).2.2.1,(h i).2.1,(h i).2.2.2⟩⟩

theorem stock_factor (h : p∈atProduct (stock k z U X) n) (i : Fin k) :
    p i∈ n.primeFactors := by
  obtain ⟨hr,rfl⟩ := mem_filter.mp h
  have hp := stock_mem.mp hr
  exact Nat.mem_primeFactors.mpr ⟨(hp i).1,dvd_prod_of_mem _ (mem_univ i),
    prod_ne_zero_iff.mpr (fun j _ => (hp j).1.ne_zero)⟩

theorem stock_ic (h : p∈atProduct (stock k z U X) n) :
    quiet z n ∧ tiny U n := by
  obtain ⟨hr,rfl⟩ := mem_filter.mp h
  have hp := stock_mem.mp hr
  have he (d : ℕ) (hd : d∈ (∏ i,p i).primeFactors) : ∃ i,d=p i := by
    obtain ⟨hi,hj,_⟩ := Nat.mem_primeFactors.mp hd
    obtain ⟨i,_,hi'⟩ := (hi.prime.dvd_finsetProd_iff _).mp hj
    exact ⟨i,(Nat.prime_dvd_prime_iff_eq hi (hp i).1).mp hi'⟩
  constructor
  · intro d hd
    obtain ⟨i,rfl⟩ := he d hd
    exact (hp i).2.1
  · intro d hd
    obtain ⟨i,rfl⟩ := he d hd
    exact (hp i).2.2.2

open ArithmeticFunction in
theorem stock_degree (hs : Squarefree n) (h : p∈atProduct (stock k z U X) n) :
    degree n=k := by
    have he : degree n = ArithmeticFunction.cardFactors n :=
      cardDistinctFactors_eq_card_primeFactors.symm.trans
        ((cardDistinctFactors_eq_cardFactors_iff_squarefree hs.ne_zero).mpr hs)
    rw [he,←(mem_filter.mp h).2]
    have hp := stock_mem.mp (mem_filter.mp h).1
    have ha : ∀ s : Finset (Fin k),
        ArithmeticFunction.cardFactors (∏ i∈s,p i) = s.card := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s has ih =>
        rw [prod_insert has,card_insert_of_notMem has,cardFactors_mul (hp a).1.ne_zero
          (prod_ne_zero_iff.mpr (fun i _ => (hp i).1.ne_zero)),cardFactors_apply_prime (hp a).1,ih, add_comm]
    rw [ha,card_univ,Fintype.card_fin]

theorem mult_bound (k z U X n : ℕ) : mult k z U X n≤n.divisors.card^k := by
  have he : atProduct (stock k z U X) n ⊆ Fintype.piFinset (fun _ : Fin k => n.divisors) := by
    intro p hp
    exact Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr
      (Nat.mem_primeFactors.mp (stock_factor hp i)).2
  simpa [mult,Fintype.card_piFinset] using card_le_card he

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughArrange
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Cut
namespace Rough
open Mellin


open StepWindowRawPrimeAssembly
variable {B z n m l t X U k : ℕ} {p : Fin k → ℕ}


theorem arrange (hh : n.primeFactors.card=k) (h : p∈atProduct (stock k z U X) n) :
    ∃ σ,permute hh σ=p := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card n.primeFactors=k by simp [hh])
  let b := fun i => (⟨p i,stock_factor h i⟩ : n.primeFactors)
  have hb : Function.Surjective b := by
    rintro ⟨d,hd⟩
    obtain ⟨hi,hj,_⟩ := Nat.mem_primeFactors.mp hd
    rw [←(mem_filter.mp h).2] at hj
    obtain ⟨i,_,hi'⟩ := (hi.prime.dvd_finsetProd_iff _).mp hj
    exact ⟨i,Subtype.ext ((Nat.prime_dvd_prime_iff_eq hi
      (stock_mem.mp (mem_filter.mp h).1 i).1).mp hi').symm⟩
  let σ := Equiv.ofBijective (e ∘ b) (e.surjective.comp hb).bijective_of_finite
  refine ⟨σ,funext fun i => ?_⟩
  change (e.symm (e (b i))).val=p i
  rw [e.symm_apply_apply]

theorem mult_of (hs : Squarefree n) (hn : n≤X) (hk : degree n=k)
    (hq : quiet z n) (ht : tiny U n) : mult k z U X n=k.factorial := by
  unfold degree at hk
  have he : atProduct (stock k z U X) n=univ.image (permute hk) := by
    ext p
    rw [mem_image]
    constructor
    · intro h
      obtain ⟨σ,rfl⟩ := arrange hk h
      exact ⟨σ,mem_univ _,rfl⟩
    · rintro ⟨σ,_,rfl⟩
      refine mem_filter.mpr ⟨stock_mem.mpr ?_,(perm_prod hk σ).trans
        (Nat.prod_primeFactors_of_squarefree hs)⟩
      intro i
      have h := perm_mem hk σ i
      exact ⟨Nat.prime_of_mem_primeFactors h,hq _ h,(Nat.le_of_mem_primeFactors h).trans hn,ht _ h⟩
  rw [mult,he,card_image_of_injective _ (perm_inj hk),card_univ,Fintype.card_perm,Fintype.card_fin]

theorem mult_eq (k z U : ℕ) (hs : Squarefree n) (hn : n≤X) :
    mult k z U X n=if degree n=k ∧ quiet z n ∧ tiny U n then k.factorial else 0 := by
  split
  · rename_i h
    exact mult_of hs hn h.1 h.2.1 h.2.2
  · rename_i h
    by_contra! he
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
    exact h ⟨stock_degree hs hp,stock_ic hp⟩

theorem not_quiet (hq : ¬ quiet z n) (k X U : ℕ) : mult k z U X n=0 := by
  by_contra! he
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
  exact hq (stock_ic hp).1

theorem quiet_count (n B : ℕ) : quiet B n ↔ count B n=0 := by
  simp [count,level,card_eq_zero,filter_eq_empty_iff,quiet]

theorem tiny_count (n B : ℕ) : tiny B n ↔ count B n=degree n := by
  unfold count degree level
  constructor
  · intro h; rw [filter_true_of_mem h]
  intro hh
  have he := eq_of_subset_of_card_le (filter_subset _ _) hh.ge
  exact fun p hp => (mem_filter.mp (he.symm ▸ hp : p∈n.primeFactors.filter (·≤B))).2

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughNumbers
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Cut
namespace Rough
open Mellin


open StepWindowRawPrimeAssembly
variable {B z n m l t X U k : ℕ} {p : Fin k → ℕ}


def join {R : Type*} [Field R] (mode : Bool) (p a b y : R) :=
  if mode then p-y/3 else p+(a-b)/2+y/6

def sample (mode : Bool) (B z X n : ℕ) : ℂ :=
  join mode (mult 1 z X X n) (mult 2 z X X n) (mult 2 B X X n) (mult 3 z B X n)

theorem sample_quiet (h : ¬quiet z n) (hz : z≤B) (mode : Bool) (X : ℕ) :
    sample mode B z X n=0 := by
  have hB : ¬quiet B n := fun he => h (fun p hp => hz.trans_lt (he p hp))
  simp [sample,join,not_quiet h,not_quiet hB]

theorem small_sample {k a : ℕ} (hl : k≤2 → a<k) (mode : Bool) :
    join mode (↑(if k=1 then (1:ℕ).factorial else 0):ℂ)
      (↑(if k=2 then (2:ℕ).factorial else 0):ℂ)
      (↑(if k=2 ∧ a=0 then (2:ℕ).factorial else 0):ℂ)
      (↑(if k=3 ∧ a=k then (3:ℕ).factorial else 0):ℂ) = core mode k a := by
  have h₁ : k=1 ∧ a=0 ↔ k=1 := by omega
  have h₂ : k=3 ∧ a=k ↔ k=3 ∧ a=3 := by omega
  simp only [join,core,h₁,h₂,score]
  split_ifs <;> first | omega | norm_num [Nat.factorial]

theorem sample_correct (hn : 1<n) (hu : n≤X) (hb : 1≤B) (hz : B≤z^2) (he : z≤B)
    (ht : B^2<n) (hr : n<z^5) (hs : Squarefree n) (mode : Bool) :
    sample mode B z X n = remains mode B z n := by
  by_cases hq : quiet z n
  · have hh : tiny X n := fun p hp => (Nat.le_of_mem_primeFactors hp).trans hu
    rw [signed hn hq hb hz ht hr hs]
    simp only [sample,mult_eq _ _ _ hs hu,hq,hh,and_true,true_and,quiet_count n B,tiny_count n B]
    exact small_sample (small_degree hs hb ht) mode
  rw [sample_quiet hq he,rough_only hq hn]

theorem mult_norm (hu : n≤t) (k z U X : ℕ) : ‖(mult k z U X n:ℂ)‖ ≤ (tau t:ℝ)^k := by
  rw [Complex.norm_natCast]
  exact_mod_cast (mult_bound k z U X n).trans (Nat.pow_le_pow_left (tau_bound t n hu) k)

theorem join_norm (mode : Bool) (p a b y : ℂ) :
    ‖join mode p a b y‖≤‖p‖+(‖a‖+‖b‖)+‖y‖ := by
  unfold join
  split
  · apply (norm_sub_le ..).trans
    rw [norm_div,show ‖(3:ℂ)‖=3 by norm_num]
    linarith [norm_nonneg a,norm_nonneg b,norm_nonneg y]
  · apply (norm_add_le ..).trans
    apply add_le_add
    · apply (norm_add_le ..).trans
      rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
      linarith [norm_sub_le a b,norm_nonneg a,norm_nonneg b]
    rw [norm_div,show ‖(6:ℂ)‖=6 by norm_num]
    linarith [norm_nonneg y]

theorem sample_bound (hu : n≤t) (mode : Bool) (B z X : ℕ) :
    ‖sample mode B z X n‖≤(tau t:ℝ)^1 + ((tau t:ℝ)^2+(tau t:ℝ)^2) + (tau t:ℝ)^3 :=
  (join_norm ..).trans (add_le_add (add_le_add (mult_norm hu 1 _ _ _)
    (add_le_add (mult_norm hu 2 _ _ _) (mult_norm hu 2 _ _ _))) (mult_norm hu 3 _ _ _))

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughBlend
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
namespace Cut
namespace Rough
open Mellin

variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u β γ : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t X B Z : ι → ℕ}

structure Zone (γ β : ℝ) : Prop where
  low : 1/3<γ
  high : γ<2/5
  endpt : β=1-2*γ

theorem Zone.facts (h : Zone γ β) :
    1/6<β ∧ β<γ ∧ γ<1/2 ∧ γ<2*β ∧ 1<5*β := by
  obtain ⟨_,_,rfl⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem sample_cost (ht : Count s t 1) (mode : Bool) (X B Z : ι → ℕ) :
    SizeOn s t fun i n => sample mode (B i) (Z i) (3*X i) n -
      remains mode (B i) (Z i) n := by
  have h := ht.tau_rate.rate
  have g := ((h.pow 1).add ((h.pow 2).add (h.pow 2))).add (h.pow 3)
  refine ⟨_,(g.add (h.mul (s.fixed (show (0:ℝ)<10 by norm_num)))).adjust
    (by simp),?_⟩
  refine Eventually.of_forall fun i n hn => ?_
  have hu := (mem_Icc.mp hn).2
  exact (norm_sub_le ..).trans (add_le_add (sample_bound hu mode _ _ _) ((norm_remains ..).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tau_bound _ _ hu)) (by norm_num))))

theorem close_enough (ht : Window s X l t) (hc : Live s c false d u)
    (h : Zone γ β) (hB : Count s B γ) (hZ : Count s Z β) (mode : Bool) :
    Power s c fun i => weight (l i) (t i) (fun n => sample mode (B i) (Z i) (3*X i) n -
      remains mode (B i) (Z i) n) := by
  obtain ⟨ha,hb,hh,h₁,h₂⟩ := h.facts
  refine sparse ht hc hZ ha (by linarith) (sample_cost ht.ends.2 mode X B Z) ?_
  filter_upwards [ht.band,hB.pos,hZ.le hB hb,hB.le (hZ.pow 2) (by push_cast;linarith),
    (hB.pow 2).le ht.ends.1 (by push_cast;linarith),
    ht.ends.2.lt (hZ.pow 5) (by push_cast;linarith)] with i hv hbp he hz hl hh n hn hi
  obtain ⟨hn,hu⟩ := mem_Ioc.mp hn
  have hn' := hv.1.trans_lt hn
  have hm := Nat.lt_of_succ_lt hn'
  constructor
  · by_contra hq
    exact hi (sub_eq_zero.mpr ((sample_quiet hq he mode _).trans (rough_only hq hm mode _).symm))
  · intro hs
    have hX := hv.2.2.2.2
    exact hi (sub_eq_zero.mpr (sample_correct hm (by omega) hbp hz he (hl.trans_lt hn)
      (hu.trans_lt hh) hs mode))

theorem saving (hs : s.Ultra) (ht : Window s X l t)
    (hc : Live s c false d u) (hg : Strong s c false d γ)
    (h : Zone γ β) (hB : Count s B γ) (hZ : Count s Z β) (mode : Bool) :
    Power s c fun i => weight (l i) (t i) (sample mode (B i) (Z i) (3*X i)) := by
  have hl := h.low.le
  have hh := h.facts.2.2.1
  have hv := tested (w:=fun i => keep (Z i) mode) hs ht hc hg hl hh hB hZ
    (by linarith [h.endpt]) (fun _ n => keep_le _ _ _) (Eventually.of_forall fun _ => keep_alt ..)
  obtain ⟨_,_,hu,hu',e⟩ := close_enough ht hc h hB hZ mode
  obtain ⟨_,_,hf,hf',f⟩ := hv
  obtain ⟨_,_,hw,hw',g⟩ := total_power hs ht hc hg hl hh hB mode Z
  refine ⟨_,_,max_lt hu (max_lt hf hw),hu'.add (hf'.add hw'),?_⟩
  filter_upwards [e,f,g] with i e f g F a hf ha
  have hi := e F a hf ha
  simp only [weight,remains,sub_mul,sum_sub_distrib] at hi
  exact (norm_le_norm_sub_add ..).trans (add_le_add hi
    ((norm_sub_le ..).trans (add_le_add (f F a hf ha) (g F a hf ha))))

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelStep
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

def step (N : ℕ) (X : ℝ) (l : ℕ) (j : ℕ) : ℂ :=
  if X*exp (θ N j-π)≤l+(1:ℝ)/2 then 1 else 0

def mark (l n : ℕ) : ℂ := if n≤l then 1 else 0

variable {N n : ℕ} {X : ℝ} {m : ℤ}

theorem step_approx (hN : 0<N) (hX : 0<X) (hl : X≤3*n) (hu : (n:ℝ)≤3*X)
    (l : ℕ) :
    ‖smooth N (step N X l) (angle X n) - mark l n‖ ≤ 32*(2*(X*exp π))/N := by
  obtain ⟨ha,_⟩ := angle_ok hX hl hu
  have hn : (0:ℝ)<n := by linarith
  have e : X*exp (angle X n-π)=n := by
    rw [angle,add_sub_cancel_left,exp_log (by positivity),mul_div_cancel₀ _ hX.ne']
  have hx : angle X n ≤ 2*π := by linarith [(abs_le.mp ha).2,pi_gt_three]
  rw [←add_zero (_/_),←mul_zero (2:ℝ)]
  apply approximate hN (by positivity) le_rfl ha
  intro j hj
  have ht : θ N j≤2*π := by
    unfold θ
    have hj' : (j:ℝ)<4*N := by exact_mod_cast mem_range.mp hj
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    gcongr
  have t := mul_le_mul_of_nonneg_left (exp_sub_le (y:=angle X n) ht) hX.le
  have u := mul_le_mul_of_nonneg_left (exp_sub_le (y:=θ N j) hx) hX.le
  rw [abs_sub_comm] at t
  unfold step mark
  split_ifs with h h' h'
  · rw [sub_self,norm_zero];positivity
  · have a : (l:ℝ)+1≤n := by exact_mod_cast Nat.lt_of_not_ge h'
    rw [sub_zero,norm_one]
    linarith
  · have a : (n:ℝ)≤l := by exact_mod_cast h'
    rw [zero_sub,norm_neg,norm_one]
    linarith
  · rw [sub_self,norm_zero];positivity

theorem step_initial (hX : 0<X) (N l : ℕ) :
    ∃ t : ℕ,t≤4*N ∧ ∀ z : ℕ → ℂ, (∑ j∈range (4*N),step N X l j*z j) =
      ∑ j∈range t,z j := by
  let V := (range (4*N)).filter (fun j => X*exp (θ N j-π)≤l+(1:ℝ)/2)
  have h : ∀ j∈V,∀ k≤j,k∈V := by
    intro j hj k hk
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr (hk.trans_lt (mem_range.mp hj)),le_trans ?_ h⟩
    unfold θ
    gcongr
  have hv : V=range V.card := by
    apply eq_of_subset_of_card_le _ (by simp)
    intro j hj
    have hi : range (j+1)⊆V := fun k hk => h j hj k (Nat.le_of_lt_succ (mem_range.mp hk))
    have := card_le_card hi
    rw [card_range] at this
    exact mem_range.mpr this
  refine ⟨_,by simpa using card_le_card (show V⊆range (4*N) from filter_subset _ _),?_⟩
  intro z
  rw [←hv]
  simp [V,sum_filter,step,ite_mul]

end Kernel

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelCoeff
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

variable {N n : ℕ} {X : ℝ} {m : ℤ}

theorem step_sum (hX : 0<X) (hN : 0<N) (hm : radius N m) (l : ℕ) :
    ‖∑ j∈range (4*N),step N X l j * conj (wave m (θ N j))‖ ≤
       (36*N)/(1+|(m:ℝ)|) := by
  obtain ⟨t,ht,hv⟩ := step_initial hX N l
  rw [hv,←map_sum,RCLike.norm_conj]
  let δ := (m:ℝ)*(2*π/(4*N))
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have he : |δ|≤2*π-1 := by
    have h : |(m:ℝ)| ≤ 2*N := by unfold radius at hm;exact_mod_cast hm
    rw [show δ=(m:ℝ)*(2*π/(4*N)) by rfl,abs_mul,abs_of_pos (by positivity:0<2*π/(4*(N:ℝ)))]
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0≤2*π/(4*N))).trans ?_
    rw [show 2*(N:ℝ)*(2*π/(4*N))=π by field_simp;ring]
    linarith [Real.pi_gt_three]
  have hd : |(m:ℝ)|≤N*|δ| := by
    unfold δ
    rw [abs_mul,abs_of_pos (by positivity:0<2*π/(4*(N:ℝ))),←mul_assoc,
      ←mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show (2:ℝ)≤π by linarith [pi_gt_three]) (show 0≤(N:ℝ)*|(m:ℝ)| by positivity)]
  have e : ∑ j∈range t,wave m (θ N j) = seq t δ := by
    apply sum_congr rfl
    intro j _
    rw [ω,wave_scale]
    unfold δ wave
    push_cast;ring_nf
  rw [e,le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left (decay he t) hn.le
  have ht' : (t:ℝ)≤4*N := by exact_mod_cast ht
  nlinarith [mul_le_mul_of_nonneg_right hd (norm_nonneg (seq t δ)),seq_le t δ]

theorem fiber_size (N : ℕ) (m : ℤ) :
    #{p∈Nodes N|freq p=m} ≤ N*N := by
  have hi : Set.InjOn Prod.fst (↑{p∈Nodes N|freq p=m} : Set ((ℕ×ℕ)×ℕ)) := by
    rintro ⟨⟨a,b⟩,c⟩ h ⟨⟨a',b'⟩,c'⟩ h' he
    have h₁ := (mem_filter.mp (show ((a,b),c)∈{p∈Nodes N|freq p=m} from h)).2
    have h₂ := (mem_filter.mp (show ((a',b'),c')∈{p∈Nodes N|freq p=m} from h')).2
    simp only [freq] at h₁ h₂
    simp only [Prod.mk.injEq] at he ⊢
    omega
  rw [←card_image_of_injOn hi]
  have hs : ({p∈Nodes N|freq p=m}.image Prod.fst) ⊆ range N ×ˢ range N := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (mem_filter.mp hp).1).1
  simpa using card_le_card hs

theorem step_coef (hX : 0<X) (hN : 0<N) (hm : radius N m) (l : ℕ) :
    ‖coef N (step N X l) m‖ ≤ 9/(1+|(m:ℝ)|) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  rw [coef,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,
    show ‖(4:ℂ)‖=4 by norm_num,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ _p∈{p∈Nodes N|freq p=m},
      (36*N)/(1+|(m:ℝ)|)) ?_ ?_)
  · refine sum_le_sum fun p hp => ?_
    rw [(mem_filter.mp hp).2]
    exact step_sum hX hN hm l
  · rw [sum_const,nsmul_eq_mul]
    have hc := Nat.cast_le (α:=ℝ) |>.mpr (fiber_size N m)
    rw [Nat.cast_mul] at hc
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

end Kernel

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeConv
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {N H : ℕ} {A D X : ℝ} {m : ℤ}

def part (m : ℤ) := 1/(1+|(m:ℝ)|)
def tax (N : ℕ) := Single.totalToll (finer (2*N))

theorem part_pos (m : ℤ) : 0<part m := by unfold part;positivity

theorem part_sub (m j : ℤ) :
    part j * part (m+j) ≤ part m * (part j + part (m+j)) := by
  unfold part
  push_cast
  field_simp
  have h := abs_sub ((m:ℝ)+j) (j:ℝ)
  rw [add_sub_cancel_right] at h
  linarith

theorem part_cost (hn : 0<N) (hm : radius N m) :
    (∑ j∈spectrum N,part (m+j)) ≤ tax N := by
  let V := (spectrum N).image (m+·)
  rw [show (∑ j∈spectrum N,part (m+j)) = ∑ j∈V,part j from
    (sum_image (by intro i _ j _ h; exact add_left_cancel h)).symm]
  apply harmonic_cap (N:=2*N) (by positivity)
  intro j hj
  obtain ⟨j,hj₀,rfl⟩ := mem_image.mp hj
  have h : |(m:ℝ)+j| ≤ 2*((2*N:ℕ):ℝ) := by
    have h : |m+j|≤2*((2*N:ℕ):ℤ) := by
      have := Kernel.width hj₀
      simp only [radius,abs_le] at this hm ⊢
      omega
    exact_mod_cast h
  rw [Int.cast_add,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact h

theorem part_sum (hn : 0<N) :
    (∑ j∈spectrum N,part j) ≤ tax N := by
  simpa using part_cost (m:=0) hn (by simp [radius])

theorem combined (hn : 0<N) (hm : radius N m) (hA : 0≤A) (hD : 0≤D) :
    (∑ j∈spectrum N, (9*part j)*(A+D*part (m+j))) ≤
      9*tax N*(A+2*D*part m) := by
  have h := part_sum hn
  have e := part_cost hn hm
  apply le_trans (b:=∑ j∈spectrum N,(9*A*part j + 9*D*part m*(part j + part (m+j))))
  · apply sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_left (part_sub m j) (by positivity : (0:ℝ)≤9*D)
    linarith
  · rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib]
    have := part_pos m
    exact (add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add h e) (by positivity))).trans_eq (by ring)

theorem paid (hX : 0<X) (hn : 0<N) (hm : radius N m) (l : ℕ)
    (hA : 0≤A) (hD : 0≤D) {f : ℤ → ℂ}
    (h : ∀ j : ℤ,radius (2*N) j → ‖f j‖≤A+D*part j) :
    ‖∑ j∈spectrum N,shift (coef N (step N X l)) (0-log X) j * f (m+j)‖≤
      9*tax N*(A+2*D*part m) := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (combined hn hm hA hD)
  apply sum_le_sum
  intro j hj
  have hh := Kernel.width hj
  rw [shift,norm_mul,norm_mul,wave_unit,mul_one]
  refine mul_le_mul ((step_coef hX hn hh l).trans_eq (by unfold part;ring))
    (h _ ?_) (norm_nonneg _) (by have := part_pos j;positivity)
  simp only [radius,abs_le] at hh hm ⊢
  omega

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeStep
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {α : Type*} {U : Finset α} {n : α → ℕ} {q : ℕ}
    {N H : ℕ} {A D X C Q : ℝ} {m : ℤ}

def markError (X C : ℝ) (N : ℕ) := C*(32*(2*(X*exp π))/N)

theorem prefix_bound (hX : 0<X) (hn : 0<N) (hm : radius N m) (l : ℕ)
    (hu : ∀ i∈U,X≤3*n i ∧ (n i:ℝ)≤3*X) (hc : (U.card:ℝ)≤C)
    (χ : DirichletCharacter ℂ q) (hA : 0≤A) (hD : 0≤D)
    (h : ∀ j : ℤ,radius (2*N) j →
      ‖∑ i∈U,χ (n i:ZMod q)*wave j (log (n i))‖≤A+D*part j) :
    ‖∑ i∈U with n i≤l,χ (n i:ZMod q)*wave m (log (n i))‖≤
      markError X C N + 9*tax N*(A+2*D*part m) := by
  let z := fun i => χ (n i:ZMod q)*wave m (log (n i))
  let g := fun i => smooth N (step N X l) (angle X (n i))
  have he : (∑ i∈U with n i≤l, z i) = ∑ i∈U,mark l (n i) * z i := by
    simp [sum_filter,mark,ite_mul]
  rw [he]
  apply (norm_le_norm_sub_add _ (∑ i∈U,g i*z i)).trans
  refine add_le_add ?_ ?_
  · rw [←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine le_trans (b:=∑ _i∈U,32*(2*(X*exp π))/N) (sum_le_sum ?_) ?_
    · intro i hi
      rw [←sub_mul,norm_mul,norm_sub_rev]
      have hz : ‖z i‖≤1 := by
        unfold z
        rw [norm_mul,wave_unit,mul_one]
        exact χ.norm_le_one _
      exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans
        (step_approx hn hX (hu i hi).1 (hu i hi).2 l)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
  · apply le_trans _ (paid hX hn hm l hA hD h)
    apply le_of_eq
    congr 1
    simp only [mul_sum]
    rw [sum_comm (s:=spectrum N)]
    apply sum_congr rfl
    intro i hi
    have hni : 0<n i := by
      have : (0:ℝ)<n i := by linarith [(hu i hi).1]
      exact_mod_cast this
    unfold g
    rw [smooth_poly,work_shift (Y:=1) hX one_pos hni,log_one,div_one,poly,sum_mul]
    apply sum_congr rfl
    intro j hj
    have ha : wave (m+j) (log (n i)) = wave m (log (n i))*wave j (log (n i)) := by
      unfold wave;rw [←Complex.exp_add];push_cast;ring_nf
    rw [ha];unfold z;ring

def strip (U : Finset α) (n : α → ℕ) (l t : ℕ) :=
  U.filter (fun i => l<n i ∧ n i≤t)

theorem strip_bound (hX : 0<X) (hn : 0<N) (hm : radius N m) {l t : ℕ} (hl : l≤t)
    (hu : ∀ i∈U,X≤3*n i ∧ (n i:ℝ)≤3*X) (hc : (U.card:ℝ)≤C)
    (χ : DirichletCharacter ℂ q) (hA : 0≤A) (hD : 0≤D)
    (h : ∀ j : ℤ,radius (2*N) j →
      ‖∑ i∈U,χ (n i:ZMod q)*wave j (log (n i))‖≤A+D*part j) :
    ‖∑ i∈strip U n l t,χ (n i:ZMod q)*wave m (log (n i))‖≤
      2*(markError X C N + 9*tax N*(A+2*D*part m)) := by
  have he : strip U n l t={i∈U|n i≤t}\{i∈U|n i≤l} := by
    ext i
    by_cases h : i∈U <;> simp [strip,h] <;> omega
  rw [he,sum_sdiff_eq_sub (show {i∈U|n i≤l} ⊆ {i∈U|n i≤t} from fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans hl⟩),two_mul]
  exact (norm_sub_le ..).trans (add_le_add (prefix_bound hX hn hm t hu hc χ hA hD h)
    (prefix_bound hX hn hm l hu hc χ hA hD h))

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeRich
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

open StepWindowPrimeBlock StepWindowExactEndpoints StepWindowRectangularMellin

def Rich {α : Type*} (U : Finset α) (n : α → ℕ) (N : ℕ) (Q A D : ℝ) :=
  ∀ (q : ℕ) [NeZero q],(q:ℝ)≤Q → ∀ (χ : DirichletCharacter ℂ q),
    ∀ m : ℤ,radius (2*N) m →
      ‖∑ i∈U,χ (n i:ZMod q) * wave m (log (n i))‖ ≤
        A+(if χ=1 then D else 0)*part m

theorem rich_box :
    ∃ C : ℝ,1≤C ∧ ∀ (k N : ℕ) (X : ℝ) (Y a b : Fin k → ℝ),
    0<k → 2≤X → (N:ℝ)≤X^3 →
    (∀ i, 2≤Y i ∧ Y i≤2*X ∧ Y i≤a i ∧ a i≤b i ∧ b i≤2*Y i) →
    (∏ i,Y i)≤X →
    Rich (block a b) item N X (error C X k) (boxCost C X k) := by
  obtain ⟨C,hc,h⟩ := rectangle_bound riemann
  refine ⟨C,hc,?_⟩
  intro k N X Y a b hk hx hn hy hp q _ hq χ m hm
  have hl : |(m:ℝ)|≤2*((2*N:ℕ):ℝ) := by exact_mod_cast (show |m|≤2*((2*N:ℕ):ℤ) from hm)
  have ht : |-(m:ℝ)|≤8*X^3 := by
    rw [abs_neg];push_cast at hl
    linarith [abs_nonneg (m:ℝ)]
  have e := h k q χ X 2 (-(m:ℝ)) Y a b hk hx le_rfl hq ht hy hp
  dsimp only at e
  rw [abs_neg] at e
  have hr := atom_product q χ (-(m:ℝ)) (fun i => primeIco (a i) (b i))
    (fun i p h => ((mem_filter.mp h).2.1).ne_zero)
  have hC := cap_pos (show 0<C by linarith) hx
  have hX : 0<X := by linarith
  have h₂ : ((2:ℝ)^k-1)*cap C X^k*X/(sqrt 2*(1+|(m:ℝ)|)) ≤
      2^k*cap C X^k*X/(1+|(m:ℝ)|) := by
    have hs : 1≤ sqrt 2 := by norm_num
    gcongr
    · linarith
    · exact le_mul_of_one_le_left (by positivity) hs
  have he : (∑ p∈block a b,χ (item p:ZMod q)*wave m (log (item p))) =
      ∏ i,prime q χ (-(m:ℝ)) (a i) (b i) := by
    unfold prime
    rw [←hr]
    refine sum_congr rfl fun p _ => ?_
    simp only [item,wave_eq,Nat.cast_prod]
  rw [he]
  by_cases hχ : χ=1
  · simp only [ite_eq_left hχ] at e ⊢
    apply (norm_le_norm_sub_add _ (∏ i,model (-(m:ℝ)) (a i) (b i))).trans
    apply (add_le_add e (model_le hk hy hp m)).trans
    unfold boxCost part
    rw [←div_eq_mul_one_div,add_div,add_div]
    change error C X k + _ + _ ≤ _
    have h₁ : 0≤cap C X^k*X/(1+|(m:ℝ)|) := by positivity
    unfold cap at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  · simp only [ite_eq_right hχ,sub_zero,add_zero,zero_mul] at e ⊢
    exact e

variable {α : Type*} {U : Finset α} {n : α → ℕ} {q : ℕ} [NeZero q]
    {N H : ℕ} {A D X C Q : ℝ} {m : ℤ}

theorem Rich.size (h : Rich U n N Q A D) (hq : 1≤Q) : (U.card:ℝ)≤A+D := by
  have e := h 1 (by simpa using hq) 1 0 (by simp [radius])
  have hu : ∀ x : ZMod 1,IsUnit x := fun x => by
    rw [Subsingleton.elim x 1]
    exact isUnit_one
  simpa [MulChar.one_apply (hu _),wave,part] using e

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeSharp
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {α : Type*} {U : Finset α} {n : α → ℕ} {q : ℕ} [NeZero q]
    {N H : ℕ} {A D X C Q : ℝ} {m : ℤ}

def first (X A D : ℝ) (N : ℕ) :=
  2*(markError X (A+D) N + 9*tax N*A)
def second (X A D : ℝ) (N H : ℕ) :=
  first X A D N*(1+2*H) + 36*tax N*D

theorem Rich.cut (h : Rich U n N Q A D) (hX : 0<X) (hn : 0<N) (hh : H≤N)
    {l t : ℕ} (hl : l≤t) (hq : 1≤Q)
    (hu : ∀ i∈U,X≤3*n i ∧ (n i:ℝ)≤3*X)
    (hA : 0≤A) (hD : 0≤D) (ht : 0≤tax N) :
    Nonprincipal (strip U n l t) n (fun _ => 1) H Q (first X A D N) ∧
    Slow (strip U n l t) n (fun _ => 1) H Q (second X A D N H) := by
  have hw : ∀ m : ℤ, radius H m → radius N m := by
    unfold radius
    intro m hm
    omega
  constructor
  · intro q _ hQ χ hχ m hm
    simp only [one_mul]
    have e := strip_bound hX hn (hw _ hm) hl hu (h.size hq) χ hA (le_refl 0)
      (fun j hj => by simpa [hχ] using h q hQ χ j hj)
    simpa [first] using e
  · intro q _ hQ χ m hm
    simp only [one_mul]
    refine le_trans (strip_bound hX hn (hw _ hm) hl hu (h.size hq) χ hA hD ?_) ?_
    · intro j hj
      apply le_trans (h q hQ χ j hj)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by split;exact le_rfl;exact hD)
        (part_pos j).le)
    · have hF : 0≤first X A D N := by unfold first markError;positivity
      have h₁ : |(m:ℝ)|≤2*H := by exact_mod_cast (show |m|≤2*(H:ℤ) from hm)
      rw [show 2*(markError X (A+D) N + 9*tax N*(A+2*D*part m)) =
        first X A D N+36*tax N*D/(1+|(m:ℝ)|) by unfold part first;ring,second,add_div]
      refine add_le_add ?_ le_rfl
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) hF

end Prime

end ChenMoving.Mellin
end
end
