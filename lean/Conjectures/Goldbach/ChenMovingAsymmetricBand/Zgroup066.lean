import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup065
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup060

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeSharpRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {ι α : Type*} {s : Scale ι} {U : ι → Finset α} {n : ι → α → ℕ}
  {Q A D X : ι → ℝ} {N H l t : ι → ℕ}

theorem tax_rate (hn : Count s N 2) :
    Rate s (fun i => tax (N i)) 0 := by
  have he : Count s (fun i => finer (2*N i)) 2 :=
    (((s.fixed (by positivity : (0:ℝ)<4*π)).mul ((s.c 2).mul hn).rate).adjust
      (by norm_num)).integer (by norm_num)
  exact ((s.fixed zero_lt_one).add (he.harmonic.smul (by norm_num : (0:ℝ)<40))).adjust
    (max_self 0)

theorem first_rate (hx : Rate s X 1) (ha : Rate s A (1/2)) (hd : Rate s D 1)
    (hn : Count s N 2) : Rate s (fun i => first (X i) (A i) (D i) (N i)) (1/2) := by
  have e := (ha.add hd).mul ((((hx.mul (s.fixed (exp_pos π))).smul
    (by norm_num : (0:ℝ)<2)).smul (by norm_num : (0:ℝ)<32)).div hn.rate)
  have f := ((tax_rate hn).smul (by norm_num : (0:ℝ)<9)).mul ha
  exact ((e.add f).smul (by norm_num)).adjust (by norm_num)

theorem second_rate (hx : Rate s X 1) (ha : Rate s A (1/2)) (hd : Rate s D 1)
    (hn : Count s N 2) (hh : Count s H (1/3)) :
    Rate s (fun i => second (X i) (A i) (D i) (N i) (H i)) 1 := by
  have h := (s.fixed zero_lt_one).add (hh.rate.smul (by norm_num : (0:ℝ)<2))
  have g := ((tax_rate hn).smul (by norm_num : (0:ℝ)<36)).mul hd
  exact (((first_rate hx ha hd hn).mul h).add g).adjust (by norm_num)

theorem cut_regular (hx : Rate s X 1) (hq : Rate s Q 1)
    (ha : Rate s A (1/2)) (hd : Rate s D 1) (hn : Count s N 2)
    (hr : ∀ᶠ i in s.l,Rich (U i) (n i) (N i) (Q i) (A i) (D i))
    (hu : ∀ᶠ i in s.l,l i≤t i ∧ ∀ j∈U i,X i≤3*n i j ∧ (n i j:ℝ)≤3*X i) :
    Regular s (fun i => strip (U i) (n i) (l i) (t i)) n (fun _ _ => 1) Q := by
  intro H hH
  refine ⟨_,_,first_rate hx ha hd hn,second_rate hx ha hd hn hH,?_⟩
  filter_upwards [hx.pos,hq.grow zero_lt_one |>.eventually (eventually_ge_atTop 1),
    ha.pos,hd.pos,hn.pos,(tax_rate hn).pos,hH.le hn (by norm_num),hr,hu]
    with i hx hq ha hd hn ht hh hr hu
  exact ⟨fun _ hj => Nat.zero_lt_of_lt (mem_filter.mp hj).2.1,
    hr.cut hx hn hh hu.1 hq hu.2 ha.le hd.le ht.le⟩

theorem strip_regular {k : ℕ} (hk : 0<k) (hx : Rate s X 1) (hq : Rate s Q 1)
    {y a c : ι → Fin k → ℝ}
    (h : ∀ᶠ i in s.l,(∀ j, 2≤y i j ∧ y i j≤2*Q i ∧ y i j≤a i j ∧
        a i j≤c i j ∧ c i j≤2*y i j) ∧ (∏ j,y i j)≤Q i)
    (hu : ∀ᶠ i in s.l,l i≤t i ∧
      ∀ p∈block (a i) (c i), X i≤3*item p ∧ (item p:ℝ)≤3*X i) :
    Regular s (fun i => strip (block (a i) (c i)) item (l i) (t i))
      (fun _ => item) (fun _ _ => 1) Q := by
  obtain ⟨C,hC,h₁⟩ := rich_box
  have hn := ((hq.pow 2).adjust (show (↑(2:ℕ):ℝ)*1 = 2 by norm_num)).integer (by norm_num)
  exact cut_regular hx hq (error_rate hq (by linarith : 0<C) k)
    (box_rate hq (by linarith : 0<C) k) hn (by
      filter_upwards [h,hn.rate.lt (hq.pow 3) (by norm_num),
        (hq.grow zero_lt_one).eventually (eventually_ge_atTop 2)]
        with i hi hj hh
      exact h₁ k _ _ _ _ _ hk hh hj.le hi.1 hi.2) hu

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughCells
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


open StepWindowRawPrimeAssembly StepWindowExactEndpoints
variable {k z U X n H N l t : ℕ} {p r : Fin k → ℕ}


def cellSet (X k : ℕ) := Fintype.piFinset (fun _ : Fin k => range (span X))
def bot (z : ℕ) (r : Fin k → ℕ) (i : Fin k) := max ((z+1:ℕ):ℝ) (ratio^(r i))
def top (U X : ℕ) (r : Fin k → ℕ) (i : Fin k) :=
  min (((min U (3*X):ℕ):ℝ)+1) (ratio^(r i+1))
def volume (z U X : ℕ) (r : Fin k → ℕ) := Prime.block (bot z r) (top U X r)

theorem cells_card (k X : ℕ) : (cellSet X k).card=span X^k := by
  simp [cellSet,Fintype.card_piFinset]

theorem volume_mem : p∈volume z U X r ↔ p∈stock k z U (3*X) ∧
      ∀ i,ratio^(r i)≤(p i:ℝ) ∧ (p i:ℝ)<ratio^(r i+1) := by
  have hu (i) : 0≤top U X r i :=
    le_min (by positivity) (pow_nonneg ratio_pos.le _)
  have hv (i : Fin k) : (p i:ℝ)<((min U (3*X):ℕ):ℝ)+1 ↔ p i≤ min U (3*X) := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,Nat.cast_lt];omega
  simp only [volume,Prime.block,Fintype.mem_piFinset,left_mem (hu _),stock_mem]
  simp only [bot,top,max_le_iff,lt_min_iff,Nat.cast_le,hv,le_min_iff]
  exact ⟨fun h => ⟨fun i => ⟨(h i).1,(h i).2.1.1,(h i).2.2.1.2,(h i).2.2.1.1⟩,
    fun i => ⟨(h i).2.1.2,(h i).2.2.2⟩⟩,fun h i => ⟨(h.1 i).1,⟨(h.1 i).2.1,(h.2 i).1⟩,
      ⟨⟨(h.1 i).2.2.2,(h.1 i).2.2.1⟩,(h.2 i).2⟩⟩⟩

theorem split_stock (k z U X : ℕ) (g : (Fin k → ℕ) → ℂ) :
    ∑ p∈stock k z U (3*X),g p = ∑ r∈cellSet X k,∑ p∈volume z U X r,g p := by
  have hu : stock k z U (3*X) = (cellSet X k).biUnion (volume z U X) := by
    ext p
    rw [mem_biUnion]
    constructor
    · intro hp
      have hh := stock_mem.mp hp
      choose r hr hx using fun i => cell (hn:= (hh i).1.pos) (hu:=(hh i).2.2.1)
      exact ⟨r,Fintype.mem_piFinset.mpr hr,volume_mem.mpr ⟨hp,hx⟩⟩
    · rintro ⟨r,_,hp⟩
      exact (volume_mem.mp hp).1
  rw [hu]
  apply sum_biUnion
  intro a _ b _ hab
  apply disjoint_left.mpr
  intro p hp hq
  exact hab (funext fun i => cell_unique ((volume_mem.mp hp).2 i) ((volume_mem.mp hq).2 i))

theorem split_mult (k z U X l t : ℕ) (g : ℕ → ℂ) :
    weight l t (fun n => (mult k z U (3*X) n:ℂ)) g =
      ∑ r∈cellSet X k, ∑ p∈Prime.strip (volume z U X r) Prime.item l t,g (Prime.item p) := by
  have hh : ∀ p∈Prime.strip (stock k z U (3*X)) Prime.item l t,Prime.item p∈Ioc l t :=
    fun _ hp => mem_Ioc.mpr (mem_filter.mp hp).2
  refine Eq.trans (b:=∑ p∈Prime.strip (stock k z U (3*X)) Prime.item l t,g (Prime.item p)) ?_ ?_
  · rw [←sum_fiberwise_of_maps_to hh]
    unfold weight
    refine sum_congr rfl fun n hn => ?_
    have he : (Prime.strip (stock k z U (3*X)) Prime.item l t).filter (fun p => Prime.item p=n) =
        atProduct (stock k z U (3*X)) n := by
      ext p
      rw [Prime.strip,atProduct,mem_filter,mem_filter,mem_filter]
      simp only [Prime.item]
      by_cases h : (∏ i,p i)=n
      · simp [h,(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2]
      · simp [h]
    dsimp only
    rw [he,mult,←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun p hp => congrArg g (mem_filter.mp hp).2.symm
  simp only [Prime.strip,sum_filter]
  exact split_stock k z U X _

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughNear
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


open StepWindowRawPrimeAssembly StepWindowExactEndpoints
variable {k z U X n H N l t : ℕ} {p r : Fin k → ℕ}


theorem cell_sides (hp : p∈volume z U X r) :
    (∏ i,bot z r i)≤(Prime.item p:ℝ) ∧ (Prime.item p:ℝ)≤ ∏ i,top U X r i := by
  have he := fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2.2
  rw [Prime.item,Nat.cast_prod]
  exact ⟨Finset.prod_le_prod₀ (fun i _ => le_max_of_le_left (Nat.cast_nonneg _))
    (fun i _ => (he i).1),Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
      (fun i _ => (he i).2.le)⟩

theorem restrictions (hk : k≤3) (hz : 1≤z) (ht : Band X l t)
    (hm : (Prime.strip (volume z U X r) Prime.item l t).Nonempty) :
    (∀ i, 2≤bot z r i ∧ bot z r i≤2*(3*X) ∧ bot z r i≤bot z r i ∧
        bot z r i≤top U X r i ∧ top U X r i≤2*bot z r i) ∧
      (∏ i,bot z r i)≤3*X ∧
      ∀ p∈volume z U X r,(X:ℝ)≤3*Prime.item p ∧ (Prime.item p:ℝ)≤3*X := by
  obtain ⟨p,hp⟩ := hm
  obtain ⟨hp',hr₁,hr₂⟩ := mem_filter.mp hp
  have he (i) := (mem_filter.mp (Fintype.mem_piFinset.mp hp' i)).2.2
  have hf (i) : (2:ℝ)≤bot z r i := le_max_of_le_left (by exact_mod_cast (show 2≤z+1 by omega))
  have hv (i) : bot z r i≤top U X r i ∧ top U X r i≤ratio*bot z r i := by
    refine ⟨(he i).1.trans (he i).2.le,(min_le_right ..).trans ?_⟩
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) ratio_pos.le
  have hl (i) : 0≤bot z r i := le_trans (by norm_num) (hf i)
  have hu : (∏ i,top U X r i) ≤ (3/2:ℝ)*(∏ i,bot z r i) := by
    apply (Finset.prod_le_prod₀ (s:=univ) (fun i _ => (hl i).trans (hv i).1)
      (fun i _ => (hv i).2)).trans
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ ratio_gt.le hk).trans
      (by norm_num [ratio])) (prod_nonneg fun i _ => hl i)
  have hs := cell_sides hp'
  have h₁ : (X:ℝ)≤2*Prime.item p := by
    have := ht.2.2.2.1
    unfold cut at this
    exact_mod_cast (show X≤2*Prime.item p by omega)
  have h₂ : (Prime.item p:ℝ)≤2*X := by exact_mod_cast hr₂.trans ht.2.2.2.2
  refine ⟨fun i => ⟨hf i,?_,le_rfl,(hv i).1,?_⟩,by linarith only [hs.1,h₂,Nat.cast_nonneg (α:=ℝ) X],?_⟩
  · have he' := (stock_mem.mp (volume_mem.mp hp').1 i).2.2.1
    exact (he i).1.trans (by exact_mod_cast (show p i ≤2*(3*X) by omega))
  · exact (hv i).2.trans (mul_le_mul_of_nonneg_right (by norm_num [ratio]) (hl i))
  intro p hp
  obtain ⟨ha,hb⟩ := cell_sides hp
  exact ⟨by linarith only [ha,h₁,hu,hs.2],by linarith only [hb,h₂,hu,hs.1]⟩

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughBound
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


open StepWindowRawPrimeAssembly StepWindowExactEndpoints
variable {k z U X n H N l t : ℕ} {p r : Fin k → ℕ}

open Mellin.Prime

def stockCap (k X : ℕ) (A : ℝ) := ((cellSet X k).card:ℝ)*A

theorem stock_bound {A : ℝ} {g : ℕ → ℂ} (ha : 0≤A)
    (h : ∀ r : Fin k → ℕ,(Prime.strip (volume z U X r) Prime.item l t).Nonempty →
      ‖∑ p∈Prime.strip (volume z U X r) Prime.item l t,g (Prime.item p)‖≤A) :
    ‖weight l t (fun n => (mult k z U (3*X) n:ℂ)) g‖ ≤ stockCap k X A := by
  rw [split_mult,stockCap,←nsmul_eq_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_card_nsmul
  intro r _
  rcases (Prime.strip (volume z U X r) Prime.item l t).eq_empty_or_nonempty with he|he
  · simpa [he] using ha
  · exact h r he

theorem stock_bound_both {A D : ℝ} (ha : 0≤A) (hd : 0≤D)
    (h : ∀ r : Fin k → ℕ,(Prime.strip (volume z U X r) Prime.item l t).Nonempty →
      Nonprincipal (Prime.strip (volume z U X r) Prime.item l t) Prime.item (fun _ => 1) N (3*X) A ∧
      Slow (Prime.strip (volume z U X r) Prime.item l t) Prime.item (fun _ => 1) N (3*X) D) :
    Nonprincipal (Ioc l t) id (fun n => (mult k z U (3*X) n:ℂ)) N (3*X) (stockCap k X A) ∧
    Slow (Ioc l t) id (fun n => (mult k z U (3*X) n:ℂ)) N (3*X) (stockCap k X D) := by
  have he {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℤ) :
      (∑ n∈Ioc l t, χ ((id n:ℕ):ZMod q)*((mult k z U (3*X) n:ℂ)*wave m (Real.log (id n:ℕ)))) =
        weight l t (fun n => (mult k z U (3*X) n:ℂ)) (fun n => χ (n:ZMod q)*wave m (Real.log n)) :=
    sum_congr rfl fun n _ => mul_left_comm _ _ _
  constructor
  · intro q _ hq χ hχ m hm
    rw [he]
    apply stock_bound ha
    intro r hr
    simpa only [one_mul] using (h r hr).1 q hq χ hχ m hm
  intro q _ hq χ m hm
  rw [he,stockCap,mul_div_assoc]
  apply stock_bound (div_nonneg hd (by positivity))
  intro r hr
  simpa only [one_mul] using (h r hr).2 q hq χ m hm

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughRegular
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

variable {ι : Type*} {s : Scale ι} {X l t Z U B N : ι → ℕ}
  {b : ℝ} {Q A : ι → ℝ} {f g : ι → ℕ → ℂ}

theorem stockCap_rate (hx : Count s X 1) (k : ℕ) (ha : Rate s A b) :
    Rate s (fun i => stockCap k (X i) (A i)) b := by
  have he : Count s (fun i => (cellSet (X i) k).card) 0 := by
    simp only [cells_card,span]
    exact (((s.c 8).mul (((s.c 3).mul hx).log2 1)).pow k).adjust (by simp)
  exact (he.rate.mul ha).adjust (zero_add _)

theorem stock_regular (hx : Count s X 1) {k : ℕ} (hk : 1≤k) (hb : k≤3)
    (hz : ∀ᶠ i in s.l,1≤Z i) (ht : ∀ᶠ i in s.l,Band (X i) (l i) (t i)) (U : ι → ℕ) :
    Prime.Regular s (fun i => Ioc (l i) (t i)) (fun _ => id)
      (fun i n => (mult k (Z i) (U i) (3*X i) n:ℂ)) (fun i => 3*(X i:ℝ)) := by
  intro H hh
  obtain ⟨C,hC,h₁⟩ := Prime.rich_box
  have hq := hx.rate.smul (by norm_num : (0:ℝ)<3)
  have hn := ((hq.pow 2).adjust (show (↑(2:ℕ):ℝ)*1 = 2 by norm_num)).integer (by norm_num)
  have ha := Prime.error_rate hq (by linarith : 0<C) k
  have hd := Prime.box_rate hq (by linarith : 0<C) k
  have h₀ := Prime.first_rate hx.rate ha hd hn
  have h₂ := Prime.second_rate hx.rate ha hd hn hh
  refine ⟨_,_,stockCap_rate hx k h₀,stockCap_rate hx k h₂,?_⟩
  filter_upwards [hx.rate.pos,hz,ht,hn.rate.lt (hq.pow 3) (by norm_num),
    (hq.grow zero_lt_one).eventually (eventually_ge_atTop 2),
    ha.pos,hd.pos,hn.pos,(Prime.tax_rate hn).pos,hh.le hn (by norm_num),h₀.pos,h₂.pos]
    with i hx hz ht hj hu ha hd hn hv hh h₀ h₂
  refine ⟨fun _ hj => Nat.zero_lt_of_lt (mem_Ioc.mp hj).1,stock_bound_both h₀.le h₂.le ?_⟩
  intro r hr
  obtain ⟨hy,hp,hw⟩ := restrictions hb hz ht hr
  exact (h₁ k _ _ _ _ _ hk hu hj.le hy hp).cut hx hn hh ht.2.1
    (one_le_two.trans hu) hw ha.le hd.le hv.le
def line (l t : ℕ) (w g : ℕ → ℂ) := ∑ n∈Ioc l t,g n*w n

theorem line_join (l t : ℕ) (p a b y g : ℕ → ℂ) (mode : Bool) :
    line l t (fun n => join mode (p n) (a n) (b n) (y n)) g =
    join mode (line l t p g) (line l t a g) (line l t b g) (line l t y g) := by
  cases mode <;> simp [join,line,mul_add,mul_sub,←mul_div_assoc,sum_add_distrib,sum_sub_distrib,sum_div]
  rw [←sum_div,sum_sub_distrib]

theorem join_sum {l t : ℕ} {A B C D : ℝ} (mode : Bool) (p a b y v g : ℕ → ℂ)
    (hp : ‖∑ n∈Ioc l t,g n*(p n*v n)‖≤A)
    (ha : ‖∑ n∈Ioc l t,g n*(a n*v n)‖≤B)
    (hb : ‖∑ n∈Ioc l t,g n*(b n*v n)‖≤C)
    (hy : ‖∑ n∈Ioc l t,g n*(y n*v n)‖≤D) :
    ‖∑ n∈Ioc l t,g n*(join mode (p n) (a n) (b n) (y n)*v n)‖≤A+(B+C)+D := by
  simp_rw [mul_comm _ (v _),←mul_assoc] at hp ha hb hy ⊢
  change ‖line l t (fun n => join mode (p n) (a n) (b n) (y n)) (fun n => g n*v n)‖≤_
  rw [line_join]
  exact (join_norm ..).trans (add_le_add (add_le_add hp (add_le_add ha hb)) hy)


theorem sample_regular (hx : Count s X 1)
    (hz : ∀ᶠ i in s.l,1≤Z i) (hb : ∀ᶠ i in s.l,1≤B i)
    (ht : ∀ᶠ i in s.l,Band (X i) (l i) (t i)) (mode : Bool) :
    Prime.Regular s (fun i => Ioc (l i) (t i)) (fun _ => id)
      (fun i => sample mode (B i) (Z i) (3*X i)) (fun i => 3*(X i:ℝ)) := by
  intro H hh
  obtain ⟨_,_,ap,dp,hp⟩ := stock_regular hx (k:=1) (by decide) (by decide) hz ht (fun i => 3*X i) H hh
  obtain ⟨_,_,aa,da,ha⟩ := stock_regular hx (k:=2) (by decide) (by decide) hz ht (fun i => 3*X i) H hh
  obtain ⟨_,_,ab,db,hb⟩ := stock_regular hx (k:=2) (by decide) (by decide) hb ht (fun i => 3*X i) H hh
  obtain ⟨_,_,ay,dy,hy⟩ := stock_regular hx (k:=3) (by decide) (by decide) hz ht B H hh
  refine ⟨_,_,(((ap.add (aa.add ab)).add ay).adjust (by simp)),
    (((dp.add (da.add db)).add dy).adjust (by simp)),?_⟩
  filter_upwards [hp,ha,hb,hy] with i hp ha hb hy
  refine ⟨hp.1,?_,?_⟩
  · intro q _ hq χ hχ m hm
    exact join_sum mode _ _ _ _ (fun n : ℕ => wave m (Real.log n)) (fun n => χ (n:ZMod q))
      (hp.2.1 q hq χ hχ m hm) (ha.2.1 q hq χ hχ m hm)
      (hb.2.1 q hq χ hχ m hm) (hy.2.1 q hq χ hχ m hm)
  intro q _ hq χ m hm
  rw [add_div,add_div,add_div]
  exact join_sum mode _ _ _ _ (fun n : ℕ => wave m (Real.log n)) (fun n => χ (n:ZMod q))
    (hp.2.2 q hq χ m hm) (ha.2.2 q hq χ m hm) (hb.2.2 q hq χ m hm) (hy.2.2 q hq χ m hm)

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughOffer
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pack
open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}
variable {α : Type*} {U : ι → Finset α} {n : ι → α → ℕ} {f : ι → α → ℂ}
  {M : ι → ℝ}
variable {J N : ι → ℕ} {Q : ι → ℝ}
variable {F p : ℝ} {Y T : ι → ℕ}
variable {γ : ℝ}
def supplyPower (F γ d : ℝ) := (1/2-d)-min ((1/2-d)/4) ((1+γ-3*F)/8)

theorem supplyPower_bound (hF : 3*F<1+γ) (hd : d≤d0) :
    0< supplyPower F γ d ∧ supplyPower F γ d+d<1/2 ∧ (1/2-d)/2< supplyPower F γ d := by
  have := d0_small
  unfold supplyPower
  rw [min_def]
  split_ifs <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem supplyPower_ok (hF : 3*F<1+γ) (hb : γ≤b) (hd : d≤F) :
    2*F-d-b<2*supplyPower F γ d := by
  unfold supplyPower
  linarith only [hF,hb,hd,min_le_right ((1/2-d)/4) ((1+γ-3*F)/8)]structure Licensed (s : Scale ι) (D : ι → ℕ) (W : ι → ℕ → ℝ) (F γ : ℝ) : Prop where
  base : 1/3≤γ
  small : 3*F<1+γ
  avail : ∃ (p : ℝ) (Y T : ι → ℕ),0≤p ∧ p<γ ∧ Count s Y F ∧ Count s T p ∧
    ∀ᶠ i in s.l,Cutoff (D i) (Y i) (T i) (W i)

theorem Licensed.restrict {t : Scale ι} (h : Licensed s D W F γ) (ht : t.Finer s) :
    Licensed t D W F γ := by
  obtain ⟨p,Y,T,ha,hp,hy,hu,hz⟩ := h.avail
  exact ⟨h.base,h.small,p,Y,T,ha,hp,hy.restrict ht,hu.restrict ht,hz.filter_mono ht.le⟩

theorem offer (hs : s.Ultra) (hf : Licensed s D W F γ) (h : ScaleData s X H Z D) (ha : Allowed s X Z D P W)
    (ht : ∀ (J N : ι → ℕ) (d : ℝ), Count s N (1/3) →
      (∀ᶠ i in s.l,J i∈bins (D i)) → Count s (fun i => 2^(J i)) d →
      1/3≤d → d≤d0 →
      ∀ {t : Scale ι},t.l=s.l → (∀ i,t.X i=loc (X i)) →
      let c := fun i => chart (X i) (D i) (P i) (W i) σ (J i) (N i) (s.X i ^ (-supplyPower F γ d))
      Chart.Live t c σ d (supplyPower F γ d) → Chart.Cut.Rough.Strong t c σ d γ → Chart.Power t c (fun i => series (U i) (n i) (f i))) :
    Short s X D P W σ U n f := by
  intro J N d hn hb hj h₁ h₂
  have hy := h.loc_rate
  let t : Scale ι := ⟨s.l,fun i => loc (X i),hy.grow zero_lt_one⟩
  let c := fun i => chart (X i) (D i) (P i) (W i) σ (J i) (N i) (s.X i ^ (-supplyPower F γ d))
  have hc : Chart.Live t c σ d (supplyPower F γ d) := by
    refine ⟨hn.rate.change hy,(s.rpower _).change hy,(ha.period h).rate.change hy,
      fun _ => rfl,fun _ => rfl,?_,group_level (hj.rate.change hy) h₁ h₂,(supplyPower_bound hf.small h₂).2.2⟩
    exact ha.mono fun i hi => hi.chart_sound _ _ _ _
  have hu : t.Ultra := hs
  have hG : Chart.Cut.Rough.Strong t c σ d γ := by
    intro E b hl hu' hw
    obtain ⟨p,Y,T,ha,hp,hy',ht,hg⟩ := hf.avail
    exact packed hu ha (hp.trans_le hl) (D:=D) (W:=W) (J:=J) hg (hy'.rate.change hy)
      (ht.rate.change hy) (hc.work hw) (group_level (hj.rate.change hy) h₁ h₂) (hf.base.trans hl) hu'
      (by linarith only [hf.small,hl]) (supplyPower_ok hf.small hl)
  obtain ⟨b,B,hb',hB,ht'⟩ := ht J N d hn hb hj h₁ h₂ (t:=t) rfl (fun _ => rfl) hc hG
  refine ⟨_,(supplyPower_bound hf.small h₂).1,(supplyPower_bound hf.small h₂).2.1,b,B,hb',Rate.recover hy hB,?_⟩
  filter_upwards [show ∀ᶠ i in s.l,(c i).Has (B i) (series (U i) (n i) (f i)) from ht']
    with i hi F a hf hw
  apply le_trans (le_of_eq ?_) (hi F a hf hw)
  congr 1
  apply sum_congr rfl
  intro j _
  exact mul_right_comm _ _ _
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackRosser
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pack
open Mellin Real Topology

theorem Across.cut {D z p : ℕ} {w : ℕ → ℝ} (h : Across D z w) (hp : pivot D≤p) :
    Cutoff D D p w := by
  intro j hj
  refine ⟨(mem_Icc.mp (mem_filter.mp hj).1).2,?_⟩
  exact fun R S hr hR hs hd => h R S hr (hp.trans hR) hs hd j hj

theorem Control.mono {X H z D : ℕ} {w : ℕ → ℝ} {e f : ℝ}
    (h : Control X H z D w e) (he : e≤f) : Control X H z D w f :=
  ⟨fun r hr a ha => (h.1 r hr a ha).trans he,fun r hr a ha => (h.2 r hr a ha).trans he⟩

structure Rosser (X H z D : ℕ) (E : ℝ) : Prop where
  params : Params D z
  main : Control X H z D (mix D z) E
  upper : Control X H z D (Tw.cushion D z) E
  switch : Control X H z D (coefficients (row D) true z) E

set_option maxRecDepth 8192 in
theorem rosser {F : ℝ} (h₁ : 0<F) (h₂ : F<4/9) :
    ∃ e : ℝ,0<e ∧ ∀ᶠ X : ℕ in atTop,∀ H z : ℕ,sizes X H → 2≤z → (z:ℝ)≤(X:ℝ)^e →
      Rosser X H z (powerFloor X F) (H*(X:ℝ)^(1-e)) := by
  obtain ⟨p,hp,hp'⟩ := exists_between (show (2:ℝ)/3*F<1/3 by linarith)
  have hp₀ : 0≤p := by linarith
  obtain ⟨v,hv,hh⟩ := uniform h₁.le h₂ hp₀ hp'
  obtain ⟨e,he,he'⟩ := exists_between (show 0< min v (F/300) by positivity)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp he'
  let s : Scale ℕ := ⟨atTop,fun i => i,tendsto_natCast_atTop_atTop⟩
  have hx : Count s id 1 := s.rate
  have hD := power hx h₁.le
  have hT := power hx hp₀
  have hP := (hD.rate.real (2/3)).ceil (by
    filter_upwards [hD.pos] with i hi using one_le_rpow (Nat.one_le_cast.mpr hi) (by norm_num))
  have hZ := (((s.rpower e).add (s.fixed (show (0:ℝ)<1 by norm_num))).adjust
    (max_eq_left he.le)).pow 300
  refine ⟨e,he,?_⟩
  filter_upwards [hh,hx.pos,(s.c 2).le hD h₁,hP.le hT hp,
    (Real.tendsto_log_atTop.comp (hD.rate.grow h₁)).eventually_ge_atTop 1000000,
    hZ.lt hD.rate (by norm_num;linarith)] with X h hx hd hp hl hz
  intro H z hs h₂ hz'
  have hx : 1≤(X:ℝ) := Nat.one_le_cast.mpr hx
  have hz₁ := hz'.trans (Real.rpow_le_rpow_of_exponent_le hx ha.le)
  have he₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (show 1-v≤1-e by linarith)) (Nat.cast_nonneg H)
  have hm : Params (powerFloor X F) z := by
    apply parameters h₂ hd hl
    have hc : ((↑(z+1:ℕ):ℝ)^300)≤(powerFloor X F:ℝ) := by
      apply le_trans _ hz.le
      rw [Nat.cast_add,Nat.cast_one]
      exact pow_le_pow_left₀ (by positivity) (add_le_add_left hz' _) _
    have hg := Real.log_le_log (by positivity) hc
    rw [Real.log_pow,Nat.cast_ofNat] at hg
    simp only [id_eq]
    linarith only [hg]
  have ht := h H z hs h₂ hz₁
  refine ⟨hm,(ht _ (mix_bounded hm) ((mixture _ _).cut hp)).mono he₁,?_,?_⟩
  · exact (ht _ (coeff_bounded (base _) true z (by norm_num)) ((cushion _ _).cut hp)).mono he₁
  · exact (ht _ (coeff_bounded (row _) true z (by norm_num)) ((switched _ _).cut hp)).mono he₁

end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PaneCells
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pane
open Mellin StepWindowRawPrimeAssembly StepWindowExactEndpoints
variable {X H D a b n T i j : ℕ} {p t k : Triple} {l u : Face}
    {γ : ℝ}

def first (l : Face) (k : Triple) : Face := fun i => max (l i) (ratio^(k i))
def last (X : ℕ) (u : Face) (k : Triple) : Face := fun i => min (u i) (up X k i)
def blockAt (X : ℕ) (l u : Face) (k : Triple) := Prime.block (first l k) (last X u k)
def population (X a : ℕ) (l u : Face) := rawNat a (3*X) l u
def weight (X a H : ℕ) (l u : Face) := primeBox (3*X) a H l u

structure Range (X a : ℕ) (l u : Face) (γ : ℝ) : Prop where
  base : 2≤a
  floor : ∀ i,(a:ℝ)≤l i
  top : ∀ i,0≤u i
  bottom0 : (X:ℝ)^γ/2 ≤ l 0
  top0 : u 0 ≤ 4*(X:ℝ)^(1-γ)

structure Thin (X : ℕ) (l u : Face) (γ : ℝ) : Prop extends Narrow X 1 l u where
  bottom0 : (X:ℝ)^γ/2 ≤ l 0
  top0 : u 0 ≤ 4*(X:ℝ)^(1-γ)

theorem mem_population (hr : Range X a l u γ) :
    p∈population X a l u ↔ ∀ i,(p i).Prime ∧ l i≤(p i:ℝ) ∧ (p i:ℝ)<u i ∧ p i≤3*X := by
  rw [population,rawNat_mem]
  exact ⟨fun h i => ⟨(h i).1,(h i).2.2.2.1,(h i).2.2.2.2,(h i).2.2.1⟩,
    fun h i => ⟨(h i).1,Nat.cast_le.mp ((hr.floor _).trans (h i).2.1),
      (h i).2.2.2,(h i).2.1,(h i).2.2.1⟩⟩

theorem mem_block (hr : Range X a l u γ) :
    p∈blockAt X l u k ↔ p∈population X a l u ∧
      ∀ i,ratio^(k i)≤(p i:ℝ) ∧ (p i:ℝ)<ratio^(k i+1) := by
  have hu (i) : 0≤last X u k i :=
    le_min (hr.top _) (le_min (by positivity) (pow_nonneg ratio_pos.le _))
  have hv (i : Fin 3) : (p i:ℝ)<((3*X:ℕ):ℝ)+1 ↔ p i≤3*X := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,Nat.cast_lt];omega
  simp only [blockAt,Prime.block,Fintype.mem_piFinset,left_mem (hu _),mem_population hr]
  simp only [first,last,up,max_le_iff,lt_min_iff,hv]
  exact ⟨fun h => ⟨fun i => ⟨(h i).1,(h i).2.1.1,(h i).2.2.1,(h i).2.2.2.1⟩,
    fun i => ⟨(h i).2.1.2,(h i).2.2.2.2⟩⟩,
    fun h i => ⟨(h.1 i).1,⟨(h.1 i).2.1,(h.2 i).1⟩,
      ⟨(h.1 i).2.2.1,(h.1 i).2.2.2,(h.2 i).2⟩⟩⟩

theorem join_all (hr : Range X a l u γ) :
    population X a l u=(indices X).biUnion (blockAt X l u) := by
  ext p
  rw [mem_biUnion]
  constructor
  · intro hp
    have hh := (mem_population hr).mp hp
    choose k hk hx using fun i => cell (hn:=(hh i).1.pos) (hu:=(hh i).2.2.2)
    exact ⟨k,Fintype.mem_piFinset.mpr hk,(mem_block hr).mpr ⟨hp,hx⟩⟩
  · rintro ⟨k,_,hp⟩
    exact ((mem_block hr).mp hp).1

theorem split_all (hr : Range X a l u γ) (g : Triple → ℂ) :
    ∑ p∈population X a l u,g p=∑ k∈indices X,∑ p∈blockAt X l u k,g p := by
  rw [join_all hr]
  apply sum_biUnion
  intro a' _ b' _ hab
  apply disjoint_left.mpr
  intro p hp hq
  exact hab (funext fun i => cell_unique (((mem_block hr).mp hp).2 i)
    (((mem_block hr).mp hq).2 i))

def touched (X : ℕ) (l u : Face) (k : Triple) :=
  ∃ p∈blockAt X l u k,Prime.item p∈Ioc (cut X) (2*X)

end Pane
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PaneThin
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pane
open Mellin StepWindowRawPrimeAssembly StepWindowExactEndpoints
variable {X H D a b n T i j : ℕ} {p t k : Triple} {l u : Face}
    {γ : ℝ}

theorem one_floor (i : Fin 3) : (entry (base 1).stop (pivot 1) i:ℝ)=1 := by
  norm_num [entry,base,bandEnd,pivot]

theorem thin (hr : Range X a l u γ) (hm : touched X l u k) :
    Thin X (first l k) (last X u k) γ := by
  obtain ⟨p,hp,hh⟩ := hm
  have he (i) := (mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2.2
  have hf (i) : (2:ℝ)≤first l k i ∧ (entry (base 1).stop (pivot 1) i:ℝ)≤first l k i := by
    have h : (2:ℝ)≤a := by exact_mod_cast hr.base
    have ha := (h.trans (hr.floor i)).trans (le_max_left (l i) (ratio^(k i)))
    rw [one_floor]
    exact ⟨ha,one_le_two.trans ha⟩
  have hv (i) : first l k i≤last X u k i ∧ last X u k i≤ratio*first l k i := by
    refine ⟨(he i).1.trans (he i).2.le,(min_le_right ..).trans ((min_le_right ..).trans ?_)⟩
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) ratio_pos.le
  have hl (i) : 0≤first l k i := le_trans (by norm_num) (hf i).1
  have hu : (∏ i,last X u k i) ≤ (3/2:ℝ)*(∏ i,first l k i) := by
    apply (Finset.prod_le_prod₀ (s:=univ) (fun i _ => (hl i).trans (hv i).1) (fun i _ => (hv i).2)).trans
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by norm_num [ratio]) (prod_nonneg fun i _ => hl i)
  have hs := (sides (l:=first l k) (u:=last X u k) hp).resolve_right (not_not.mpr hl)
  have h₁ : (X:ℝ)≤2*Prime.item p := by
    have := (mem_Ioc.mp hh).1
    unfold cut at this
    exact_mod_cast (show X≤2*Prime.item p by omega)
  have h₂ : (Prime.item p:ℝ)≤2*X := by exact_mod_cast (mem_Ioc.mp hh).2
  exact ⟨⟨hf,hv,by linarith only [h₁,hu,hs.2],by linarith only [h₂,hu,hs.1]⟩,hr.bottom0.trans (le_max_left ..),(min_le_left ..).trans hr.top0⟩

theorem unpack (X a H : ℕ) (l u : Face) (I : Finset ℕ) (f : ℕ → ℂ) :
    (∑ n∈I,f n * ((weight X a H l u).coeff n:ℂ)) =
      ∑ p∈population X a l u,if Prime.item p∈I then f (Prime.item p) else 0 := by
  have he (n : ℕ) : f n * ((weight X a H l u).coeff n:ℂ) =
      ∑ p∈population X a l u,if Prime.item p=n then f n else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    simp only [weight,primeBox,Complex.ofReal_natCast,atProduct,Prime.item,population]
    rfl
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_ite_eq]

theorem packet_eq (hs : sizes X H) (hd : Range X a l u γ) (p : Pick) (w : ℕ → ℝ) (ht : T∈targets X) :
    middle (weight X a H l u) (live D w) (rowAt p true w) (offset H 2 T) H =
      ∑ k∈indices X,waveSum D p w true (blockAt X l u k) Prime.item (fun _ => 1) H (T+2) := by
  rw [middle,unpack,split_all hd]
  simp only [waveSum,Kernel.windows,Prime.rows,equivalent hs ht,mul_one]

theorem vanishes (hs : sizes X H) (hm : ¬ touched X l u k) (p : Pick) (w : ℕ → ℝ) :
    packet X H D p w (first l k) (last X u k) = 0 := by
  apply sum_eq_zero
  intro T ht
  rw [norm_eq_zero]
  apply sum_eq_zero
  intro a ha
  have he : T+2∉Ioc (Prime.item a+H) (Prime.item a+2*H) :=
    fun h => hm ⟨a,ha,inside hs ht (le_refl 2) ((equivalent hs ht _).mp h)⟩
  exact ite_eq_right he

theorem residual_le (hs : sizes X H) (hd : Range X a l u γ) (p : Pick) (w : ℕ → ℝ) :
    residual (weight X a H l u) p w true X H D 2 ≤
      ∑ k∈indices X,packet X H D p w (first l k) (last X u k) := by
  unfold residual packet
  rw [sum_comm (s:=indices X)]
  apply sum_le_sum
  intro T ht
  rw [packet_eq hs hd p w ht]
  exact norm_sum_le ..
end Pane
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PaneWorst
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Pane
open Mellin StepWindowRawPrimeAssembly StepWindowExactEndpoints
variable {X H D a b n T i j : ℕ} {p t k : Triple} {l u : Face}
    {γ : ℝ}

def neutral (X : ℝ) (i : Fin 3) := if i=0 then X^(1/2:ℝ) else X^(1/4:ℝ)

theorem worst (X H D a : ℕ) (l u : Face) (γ : ℝ) (p : Pick) (w : ℕ → ℝ) :
    ∃ f c : Face, sizes X H → Range X a l u γ → Thin X (neutral X) (neutral X) γ →
      Thin X f c γ ∧ residual (weight X a H l u) p w true X H D 2 ≤
        ((indices X).card:ℝ)*packet X H D p w f c := by
  let f := fun k => packet X H D p w (first l k) (last X u k)
  obtain ⟨k,_,hk⟩ := exists_max_image _ f (indices_nonempty X)
  have hu (hs : sizes X H) (hd : Range X a l u γ) :
      residual (weight X a H l u) p w true X H D 2 ≤ ((indices X).card:ℝ)*f k := by
    rw [←nsmul_eq_mul,←sum_const]
    exact (residual_le hs hd p w).trans (sum_le_sum hk)
  by_cases hm : touched X l u k
  · exact ⟨first l k,last X u k,fun hs hd _ => ⟨thin hd hm,hu hs hd⟩⟩
  refine ⟨neutral X,neutral X,fun hs hd hf => ⟨hf,(hu hs hd).trans ?_⟩⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold f
  rw [vanishes hs hm]
  exact sum_nonneg (fun _ _ => norm_nonneg _)

open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}
variable {α : Type*} {U : ι → Finset α} {n : ι → α → ℕ} {f : ι → α → ℂ}
  {M : ι → ℝ}
variable {J N : ι → ℕ} {Q : ι → ℝ}
variable {F : ℝ} {K Y : ι → ℕ} {l t : ι → Face}

theorem neutral_ok (h : ScaleData s X H Z D) (hg : γ≤1/2) :
    ∀ᶠ i in s.l,Thin (X i) (neutral (X i)) (neutral (X i)) γ := by
  filter_upwards [h.n.pos,h.n.rate.pos,
    (s.fixed (by norm_num : (0:ℝ)<2)).lt (h.n.rate.real (1/4)) (by norm_num),
    (s.fixed (by norm_num : (0:ℝ)<2)).lt (h.n.rate.real (1/2)) (by norm_num)] with i hn hp hg' hj
  have hh : (∏ j,neutral (X i) j)=(X i:ℝ) := by
    rw [Fin.prod_univ_three]
    norm_num [neutral]
    rw [←rpow_add hp,←rpow_add hp]
    norm_num
  have hx : (1:ℝ)≤X i := Nat.one_le_cast.mpr hn
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro j
    rw [one_floor]
    have ht : (2:ℝ)≤neutral (X i) j := by unfold neutral;split;exact hj.le;exact hg'.le
    exact ⟨ht,one_le_two.trans ht⟩
  · intro j
    exact ⟨le_rfl,le_mul_of_one_le_left (by unfold neutral;split <;> positivity) ratio_gt.le⟩
  · rw [hh];linarith only [hp]
  · rw [hh];linarith only [hp]
  · simp only [neutral,ite_true]
    linarith only [rpow_le_rpow_of_exponent_le hx hg,rpow_pos_of_pos hp γ]
  · simp only [neutral,ite_true]
    linarith only [rpow_le_rpow_of_exponent_le hx (by linarith : (1:ℝ)/2≤1-γ),
      rpow_pos_of_pos hp (1/2)]

end Pane
end Local
end ChenMoving.Tw
end
end
