import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup037
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup036
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup001

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalCells
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin StepWindowRawPrimeAssembly StepWindowExactEndpoints
abbrev Triple := Fin 3 → ℕ
abbrev Face := Fin 3 → ℝ

variable {X H D a b n T i j : ℕ} {p t k : Triple} {l u : Face}

def ratio : ℝ := 9/8
theorem ratio_gt : 1<ratio := by norm_num [ratio]
theorem ratio_pos : 0<ratio := zero_lt_one.trans ratio_gt

def span (X : ℕ) := 8*(Nat.log 2 (3*X)+1)
def indices (X : ℕ) := Fintype.piFinset (fun _ : Fin 3 => range (span X))

theorem cell (hn : 1≤n) (hu : n≤3*X) :
    ∃ k∈range (span X),ratio^k≤(n:ℝ) ∧ (n:ℝ)<ratio^(k+1) := by
  obtain ⟨k,hk,hl⟩ := exists_nat_pow_near (show (1:ℝ)≤n from Nat.one_le_cast.mpr hn) ratio_gt
  refine ⟨k,mem_range.mpr ?_,hk,hl⟩
  have hm : (n:ℝ)<ratio^span X := by
    unfold span
    rw [pow_mul]
    have hh : (n:ℝ)<2^(Nat.log 2 (3*X)+1) := by
      exact_mod_cast hu.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) _)
    exact hh.trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num [ratio]) _)
  exact (pow_lt_pow_iff_right₀ ratio_gt).mp (hk.trans_lt hm)

theorem cell_unique {n : ℝ} (hi : ratio^i≤n ∧ n<ratio^(i+1)) (hj : ratio^j≤n ∧ n<ratio^(j+1)) :
    i=j := by
  have hx := (pow_lt_pow_iff_right₀ ratio_gt).mp (hi.1.trans_lt hj.2)
  have hy := (pow_lt_pow_iff_right₀ ratio_gt).mp (hj.1.trans_lt hi.2)
  omega

def lo (D : ℕ) (k : Triple) : Face := fun i =>
  max (entry (base D).stop (pivot D) i:ℝ) (ratio^(k i))
def up (X : ℕ) (k : Triple) : Face := fun i => min (((3*X:ℕ):ℝ)+1) (ratio^(k i+1))

def boxAt (X D : ℕ) (k : Triple) := Prime.block (lo D k) (up X k)
def full (X D : ℕ) := rawNat (base D).stop (3*X)
  (fun i => (entry (base D).stop (pivot D) i:ℝ)) (fun _ : Fin 3 => ((3*X:ℕ):ℝ)+1)

def OK (D : ℕ) := 2≤(base D).stop ∧ (base D).stop≤pivot D

theorem mem_full (hd : OK D) :
    p∈full X D ↔ ∀ i,(p i).Prime ∧ entry (base D).stop (pivot D) i ≤ p i ∧ p i≤3*X := by
  simp only [full,rawNat,mem_filter,Fintype.mem_piFinset,mem_Icc,Set.mem_Ico,Nat.cast_le]
  have hv (i : Fin 3) : (p i:ℝ)<((3*X:ℕ):ℝ)+1 ↔ p i≤3*X := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,Nat.cast_lt];omega
  simp only [hv]
  have he (i) : (base D).stop ≤ entry (base D).stop (pivot D) i := by
    unfold entry; split; exact le_rfl;exact hd.2
  exact ⟨fun h i => ⟨(h.1 i).2,h.2 i⟩,fun h =>
    ⟨fun i => ⟨⟨(he i).trans (h i).2.1,(h i).2.2⟩,(h i).1⟩,fun i => (h i).2⟩⟩
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalPartition
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin StepWindowRawPrimeAssembly StepWindowExactEndpoints
variable {X H D a b n T i j : ℕ} {p t k : Triple} {l u : Face}

theorem mem_box (hd : OK D) :
    p∈boxAt X D k ↔ p∈full X D ∧
      ∀ i,ratio^(k i)≤(p i:ℝ) ∧ (p i:ℝ)<ratio^(k i+1) := by
  have hu (i) : 0≤up X k i :=
    le_min (by positivity) (pow_nonneg ratio_pos.le _)
  have hv (i : Fin 3) : (p i:ℝ)<((3*X:ℕ):ℝ)+1 ↔ p i≤3*X := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,Nat.cast_lt];omega
  simp only [boxAt,Prime.block,Fintype.mem_piFinset,left_mem (hu _),mem_full hd]
  simp only [lo,up,max_le_iff,lt_min_iff,Nat.cast_le,hv]
  exact ⟨fun h => ⟨fun i => ⟨(h i).1,(h i).2.1.1,(h i).2.2.1⟩,
    fun i => ⟨(h i).2.1.2,(h i).2.2.2⟩⟩,fun h i => ⟨(h.1 i).1,⟨(h.1 i).2.1,(h.2 i).1⟩,
      ⟨(h.1 i).2.2,(h.2 i).2⟩⟩⟩

theorem unite (X : ℕ) (hd : OK D) : full X D = (indices X).biUnion (boxAt X D) := by
  ext p
  rw [mem_biUnion]
  constructor
  · intro hp
    have hh := (mem_full hd).mp hp
    choose k hk hx using fun i => cell (hn:= (hh i).1.pos) (hu:=(hh i).2.2)
    exact ⟨k,Fintype.mem_piFinset.mpr hk,(mem_box hd).mpr ⟨hp,hx⟩⟩
  · rintro ⟨k,_,hp⟩
    exact ((mem_box hd).mp hp).1

theorem partition (X : ℕ) (hd : OK D) (g : Triple → ℂ) :
    ∑ p∈full X D,g p = ∑ k∈indices X,∑ p∈boxAt X D k,g p := by
  rw [unite X hd]
  apply sum_biUnion
  intro a _ b _ hab
  apply disjoint_left.mpr
  intro p hp hq
  exact hab (funext fun i => cell_unique (((mem_box hd).mp hp).2 i) (((mem_box hd).mp hq).2 i))

theorem index_size (X : ℕ) : (indices X).card=span X^3 := by
  simp [indices,Fintype.card_piFinset]
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalNarrow
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin StepWindowRawPrimeAssembly StepWindowExactEndpoints
variable {X H D a b n T i j : ℕ} {p t k : Triple} {l u : Face}

structure Narrow (X D : ℕ) (l u : Face) : Prop where
  floor : ∀ i,2≤l i ∧ (entry (base D).stop (pivot D) i:ℝ)≤l i
  valid : ∀ i,l i≤u i ∧ u i≤ratio*l i
  low : (X:ℝ)≤3*(∏ i,l i)
  high : (∏ i,u i)≤3*(X:ℝ)

def meets (X D : ℕ) (k : Triple) := ∃ p∈boxAt X D k,Prime.item p∈Ioc (cut X) (2*X)

theorem sides (hp : p∈Prime.block l u) : (∏ i,l i)≤(Prime.item p:ℝ) ∧
    (Prime.item p:ℝ)≤ ∏ i,u i ∨ ¬∀ i,0≤l i := by
  by_cases hl : ∀ i,0≤l i
  · left
    have he := fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2.2
    rw [Prime.item,Nat.cast_prod]
    exact ⟨Finset.prod_le_prod₀ (fun i _ => hl i) (fun i _ => (he i).1),
      Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (he i).2.le)⟩
  · exact Or.inr hl

theorem narrow (hd : OK D) (hm : meets X D k) : Narrow X D (lo D k) (up X k) := by
  obtain ⟨p,hp,hr⟩ := hm
  have he (i) := (mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2.2
  have hf (i) : (2:ℝ)≤lo D k i ∧ (entry (base D).stop (pivot D) i:ℝ)≤lo D k i := by
    have ha : 2≤entry (base D).stop (pivot D) i := by
      unfold entry
      split
      · exact hd.1
      · exact hd.1.trans hd.2
    have hb : (2:ℝ)≤entry (base D).stop (pivot D) i := by exact_mod_cast ha
    exact ⟨hb.trans (le_max_left ..),le_max_left ..⟩
  have hv (i) : lo D k i≤up X k i ∧ up X k i≤ratio*lo D k i := by
    refine ⟨(he i).1.trans (he i).2.le,(min_le_right ..).trans ?_⟩
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) ratio_pos.le
  have hl (i) : 0≤lo D k i := le_trans (by norm_num) (hf i).1
  have hu : (∏ i,up X k i) ≤ (3/2:ℝ)*(∏ i,lo D k i) := by
    apply (Finset.prod_le_prod₀ (s:=univ) (fun i _ => (hl i).trans (hv i).1) (fun i _ => (hv i).2)).trans
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by norm_num [ratio]) (prod_nonneg fun i _ => hl i)
  have hs := (sides (l:=lo D k) (u:=up X k) hp).resolve_right (not_not.mpr hl)
  have h₁ : (X:ℝ)≤2*Prime.item p := by
    have := (mem_Ioc.mp hr).1
    unfold cut at this
    exact_mod_cast (show X≤2*Prime.item p by omega)
  have h₂ : (Prime.item p:ℝ)≤2*X := by exact_mod_cast (mem_Ioc.mp hr).2
  exact ⟨hf,hv,by linarith only [h₁,hu,hs.2],by linarith only [h₂,hu,hs.1]⟩
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalBoxSize
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin StepWindowRawPrimeAssembly StepWindowExactEndpoints
variable {X H D a b n T i j : ℕ} {p t k : Triple} {l u : Face}
variable (h : Narrow X D l u)
namespace Narrow
include h

theorem low' (i : Fin 3) : 1≤l i := one_le_two.trans (h.floor i).1
theorem pos (i : Fin 3) : 0≤l i := zero_le_one.trans (h.low' i)
theorem prod_bound : ∏ i,l i ≤ 3*(X:ℝ) :=
  (Finset.prod_le_prod₀ (fun i _ => h.pos i) (fun i _ => (h.valid i).1)).trans h.high

theorem front (i : Fin 3) : l i≤3*(X:ℝ) := by
  apply le_trans _ h.prod_bound
  let v := fun j : Fin 3 => if i=j then l i else 1
  have hv : ∏ j,v j=l i := by simp [v]
  rw [←hv]
  exact Finset.prod_le_prod₀ (fun j _ => by unfold v;split;exact h.pos i;norm_num)
    (fun j _ => by unfold v;split;subst j;exact le_rfl; exact h.low' j)

theorem inside (hp : p∈Prime.block l u) : InBox X (Prime.item p) := by
  have hh := (sides hp).resolve_right (not_not.mpr h.pos)
  have hl := Finset.prod_le_prod₀ (s:=univ) (fun _ _ => by norm_num : ∀ i : Fin 3,i∈univ → (0:ℝ)≤2)
    (fun i _ => (h.floor i).1)
  rw [prod_const,card_univ,Fintype.card_fin] at hl
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show 2<(Prime.item p:ℝ) by linarith only [hl,hh.1])
  · exact_mod_cast h.low.trans (mul_le_mul_of_nonneg_left hh.1 (by norm_num))
  · exact_mod_cast hh.2.trans h.high

theorem mass : ∑ _p∈Prime.block l u, ‖(1:ℂ)‖ ≤ 24*(X:ℝ) := by
  rw [Prime.block,sum_const,norm_one,nsmul_eq_mul,mul_one,Fintype.card_piFinset,Nat.cast_prod]
  have hh (i : Fin 3) : ((primeIco (l i) (u i)).card:ℝ) ≤ 2*u i := by
    have hl := (h.low' i).trans (h.valid i).1
    have hx : (primeIco (l i) (u i)).card≤⌊u i⌋₊+1 :=
      (card_filter_le _ _).trans_eq (card_range _)
    apply (Nat.cast_le.mpr hx).trans
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans hl),hl]
  apply (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hh i)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  linarith only [h.high]

end Narrow
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalBlock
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
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}
variable {a c : ι → Face}

def Want (s : Scale ι) (X Z D : ι → ℕ) (W : ι → ℕ → ℝ) :=
  ∀ (P : ι → Pick) (a c : ι → Face),Allowed s X Z D P W →
    (∀ᶠ i in s.l,Narrow (X i) (D i) (a i) (c i)) →
    Diffuse s X D P W true (fun i => Prime.block (a i) (c i)) (fun _ => Prime.item) (fun _ _ => 1)

def packet (X H D : ℕ) (p : Pick) (w : ℕ → ℝ) (a c : Face) :=
  ∑ T∈targets X,‖waveSum D p w true (Prime.block a c) Prime.item (fun _ => 1) H (T+2)‖

theorem tuple_layer (h : ScaleData s X H Z D) (ha : Allowed s X Z D P W)
    (hl : Rate s L 1) (hb : ∀ᶠ i in s.l,Narrow (X i) (D i) (a i) (c i))
    (hn : Want s X Z D W) :
    ∀ᶠ i in s.l,packet (X i) (H i) (D i) (P i) (W i) (a i) (c i) < H i*L i := by
  have hq := h.n.rate.smul (by norm_num : (0:ℝ)<3)
  have he : ∀ᶠ i in s.l,(∀ j,2≤a i j ∧ a i j≤2*(3*(X i:ℝ)) ∧ a i j≤a i j ∧
        a i j≤c i j ∧ c i j≤2*a i j) ∧ (∏ j,a i j)≤3*(X i:ℝ) := by
    filter_upwards [hb] with i hi
    refine ⟨fun j => ⟨(hi.floor j).1,by linarith only [hi.front j,hi.pos j],le_rfl,
      (hi.valid j).1,(hi.valid j).2.trans (mul_le_mul_of_nonneg_right (by norm_num [ratio])
      (hi.pos j))⟩,hi.prod_bound⟩
  have hr := Prime.tuple_regular (by decide : 0<3) hq he
  have ht := market h ha hl hr (hb.mono (fun _ hi _ hp => hi.inside hp))
    (h.n.rate.smul (by norm_num : (0:ℝ)<24)) (hb.mono (fun _ h => h.mass)) (hn P a c ha hb)
  filter_upwards [ht] with i hi
  specialize hi ((targets (X i)).image (·+2))
  rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)] at hi
  exact hi

def fallback (X : ℝ) (i : Fin 3) := if i=0 then X^(1/4:ℝ) else X^(3/8:ℝ)

theorem ScaleData.fallback_ok (h : ScaleData s X H Z D) :
    ∀ᶠ i in s.l,Narrow (X i) (D i) (fallback (s.X i)) (fallback (s.X i)) := by
  filter_upwards [h.lower.rate.lt (s.rpower (1/4)) (by norm_num [d0]),
    h.middle.rate.lt (s.rpower (3/8)) (by norm_num [d0]),s.rate.pos,
    (s.fixed (by norm_num : (0:ℝ)<2)).lt (s.rpower (1/4)) (by norm_num),
    (s.fixed (by norm_num : (0:ℝ)<2)).lt (s.rpower (3/8)) (by norm_num)] with i he hf hp hg hj
  have hh : (∏ j,fallback (s.X i) j)=s.X i := by
    rw [Fin.prod_univ_three]
    norm_num [fallback]
    rw [←rpow_add hp,←rpow_add hp]
    norm_num
  constructor
  · intro j
    unfold fallback entry
    split
    · exact ⟨hg.le,he.le⟩
    · exact ⟨hj.le,hf.le⟩
  · intro j
    exact ⟨le_rfl,le_mul_of_one_le_left (by unfold fallback;split <;> positivity) ratio_gt.le⟩
  · rw [hh,←h.base]
    linarith only [hp]
  · rw [hh,←h.base]
    linarith only [hp]
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalOpen
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin StepWindowRawPrimeAssembly StepWindowExactEndpoints
variable {X H D a b n T i j : ℕ} {p t k : Triple} {l u : Face}

theorem unpack (X D H : ℕ) (I : Finset ℕ) (f : ℕ → ℂ) :
    (∑ n∈I,f n * ((triples (3*X) D H).coeff n:ℂ)) =
      ∑ p∈full X D,if Prime.item p∈I then f (Prime.item p) else 0 := by
  have he (n : ℕ) : f n * ((triples (3*X) D H).coeff n:ℂ) =
      ∑ p∈full X D,if Prime.item p=n then f n else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    simp only [triples,tripleWeight,primeBox,Complex.ofReal_natCast,atProduct,Prime.item,full]
    rfl
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_ite_eq]

theorem packet_eq (hs : sizes X H) (hd : OK D) (p : Pick) (w : ℕ → ℝ) (ht : T∈targets X) :
    middle (triples (3*X) D H) (live D w) (rowAt p true w) (offset H 2 T) H =
      ∑ k∈indices X,waveSum D p w true (boxAt X D k) Prime.item (fun _ => 1) H (T+2) := by
  rw [middle,unpack,partition X hd]
  simp only [waveSum,Kernel.windows,Prime.rows,equivalent hs ht,mul_one]

theorem vanishes (hs : sizes X H) (hm : ¬ meets X D k) (p : Pick) (w : ℕ → ℝ) :
    packet X H D p w (lo D k) (up X k) = 0 := by
  apply sum_eq_zero
  intro T ht
  rw [norm_eq_zero]
  apply sum_eq_zero
  intro a ha
  have he : T+2∉Ioc (Prime.item a+H) (Prime.item a+2*H) :=
    fun h => hm ⟨a,ha,inside hs ht (le_refl 2) ((equivalent hs ht _).mp h)⟩
  exact ite_eq_right he

theorem residual_le (hs : sizes X H) (hd : OK D) (p : Pick) (w : ℕ → ℝ) :
    residual (triples (3*X) D H) p w true X H D 2 ≤
      ∑ k∈indices X,packet X H D p w (lo D k) (up X k) := by
  unfold residual packet
  rw [sum_comm (s:=indices X)]
  apply sum_le_sum
  intro T ht
  rw [packet_eq hs hd p w ht]
  exact norm_sum_le ..
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalWorst
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin StepWindowRawPrimeAssembly StepWindowExactEndpoints
variable {X H D a b n T i j : ℕ} {p t k : Triple} {l u : Face}

theorem indices_nonempty (X : ℕ) : (indices X).Nonempty := by
  apply card_pos.mp
  rw [index_size]
  unfold span
  positivity

theorem worst (X H D : ℕ) (p : Pick) (w : ℕ → ℝ) :
    ∃ a c : Face, sizes X H → OK D → Narrow X D (fallback X) (fallback X) →
      Narrow X D a c ∧ residual (triples (3*X) D H) p w true X H D 2 ≤
        ((indices X).card:ℝ)*packet X H D p w a c := by
  let f := fun k => packet X H D p w (lo D k) (up X k)
  obtain ⟨k,_,hk⟩ := exists_max_image _ f (indices_nonempty X)
  have hu (hs : sizes X H) (hd : OK D) :
      residual (triples (3*X) D H) p w true X H D 2 ≤ ((indices X).card:ℝ)*f k := by
    rw [←nsmul_eq_mul,←sum_const]
    exact (residual_le hs hd p w).trans (sum_le_sum hk)
  by_cases hm : meets X D k
  · exact ⟨lo D k,up X k,fun hs hd _ => ⟨narrow hd hm,hu hs hd⟩⟩
  refine ⟨fallback X,fallback X,fun hs hd hf => ⟨hf,(hu hs hd).trans ?_⟩⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold f
  rw [vanishes hs hm]
  exact sum_nonneg (fun _ _ => norm_nonneg _)

open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}

theorem ScaleData.card (h : ScaleData s X H Z D) :
    Count s (fun i => (indices (X i)).card) 0 := by
  simp only [index_size,span]
  exact (((s.c 8).mul (((s.c 3).mul h.n).log2 1)).pow 3).adjust (by norm_num)

theorem ScaleData.ok (h : ScaleData s X H Z D) : ∀ᶠ i in s.l,OK (D i) := by
  filter_upwards [h.params] with i hi
  exact ⟨(by have := hi.floor;have := hi.pos;omega),base_le hi.two⟩

theorem triple_test (h : ScaleData s X H Z D) (hn : Want s X Z D W) :
    Tested s X H Z D (fun i => triples (3*X i) (D i) (H i)) 2 true W := by
  intro P L hl ha
  choose a c hh using fun i => worst (X i) (H i) (D i) (P i) (W i)
  have hm := h.fallback_ok
  simp only [h.base] at hm
  have hj := (((h.range.and h.ok).and hm).mono
    (fun i hi => hh i hi.1.1.2 hi.1.2 hi.2))
  have hu := tuple_layer h ha ((hl.div h.card.rate).adjust (sub_zero _))
    (a:=a) (c:=c) (hj.mono fun i h => h.1) hn
  filter_upwards [hj,hu,h.card.rate.pos] with i hi ht hp
  exact hi.2.trans ((mul_le_mul_of_nonneg_left ht.le hp.le).trans_eq (by field_simp))
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalTransfer
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun

open Mellin

/-- The analytic input left after removing the presieve, both character
centering terms, and the large individual Mellin coefficients. -/
structure High {ι : Type*} (s : Scale ι) (X Z D : ι → ℕ) : Prop where
  direct : Need s X Z D (fun i => mix (D i) (Z i))
  cushion : Need s X Z D (fun i => Tw.cushion (D i) (Z i))
  triple : Want s X Z D (fun i => coefficients (row (D i)) true (Z i))

def Input : Prop := ∀ {s : Scale ℕ} {X H Z D : ℕ → ℕ},s.l=atTop →
    ScaleData s X H Z D → High s X Z D

theorem transfer (h : Input) : ChenMoving.claim := by
  apply result
  intro s X H Z D hs ht
  have hh := h hs ht
  exact ⟨prime_test ht hh.direct,prime_test ht hh.cushion,triple_test ht hh.triple⟩
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimePeel
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {α β : Type*} {U : Finset α} {V : Finset β} {n : α → ℕ}
  {w : α → ℂ} {A Q Z P B Y D R M : ℝ} {N : ℕ} {r : β → Line}
  {F : Finset ℤ} {a : ℤ → ℂ}

theorem cheap (hf : ∀ i∈U,0<n i)
    (h : Nonprincipal U n w N Q A) (g : Slow U n w N Q D)
    (ha : 0≤A) (hd : 0≤D) (hn : 0<N) (hp : 0≤P) (hy : 0<Y)
    (hc : ∀ j∈V,((r j).q:ℝ)≤Q)
    (hr : ∑ j∈V, ‖(r j).z‖≤R) (hz : ∑ j∈V, ‖share (r j)‖ ≤ Z)
    (hb : band F (1/(2*(N:ℝ)))) (hw : Budget F 4 P a)
    (hm : ∑ j∈F,‖a j‖≤M) :
    ‖∑ i∈U,actual V r w n i * poly F a (time n Y i)‖ ≤
      M*(R*A)+Z*(P*D*Single.totalToll (finer N)) := by
  have hR : 0≤R := (sum_nonneg (fun _ _ => norm_nonneg _)).trans hr
  have ht : 0≤Single.totalToll (finer N) := by
    unfold Single.totalToll
    have : (0:ℚ)≤harmonic (finer N) := by unfold harmonic; exact sum_nonneg fun _ _ => by positivity
    positivity
  have hu := use_twist hf h ha hc hr hy
  have he (i : α) : actual V r w n i = rows V r w n i + mainPart V r (n i)*w i := by
    simp [actual,rows,modulation_eq,sub_mul]
  simp only [he,add_mul,sum_add_distrib]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · simp only [poly,mul_sum]
    rw [sum_comm]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity)))
    rw [sum_mul]
    refine sum_le_sum fun m hm => ?_
    simp_rw [mul_left_comm (rows _ _ _ _ _) (a m)]
    rw [←mul_sum,norm_mul]
    exact mul_le_mul_of_nonneg_left (hu _ (freq_le hn hb hm)) (norm_nonneg _)
  simp only [mainPart,sum_mul,mul_assoc]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hz (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [←mul_sum,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (g.sum hf hd hn hp hy (hc _ hj) 1 hb hw |>.trans_eq (mul_assoc ..)) (norm_nonneg _)

theorem band_card (hn : 0<N) (hb : band F (1/(2*(N:ℝ)))) : F.card ≤ 5*N := by
  have he : F ⊆ Icc (-(2*(N:ℤ))) (2*(N:ℤ)) := fun i hi => mem_Icc.mpr
    (abs_le.mp (freq_le hn hb hi))
  apply (card_le_card he).trans
  rw [Int.card_Icc]
  omega

theorem sub_budget {S : Finset ℤ} (hs : S ⊆ F) (ha : Budget F 4 P a) :
    Budget S 4 P a :=
  ⟨(show mass S a≤ mass F a from
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ha.1,
    fun j hj => ha.max j (hs hj)⟩

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeCut
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {α β : Type*} {U : Finset α} {V : Finset β} {n : α → ℕ}
  {w : α → ℂ} {A Q Z P B Y D R M : ℝ} {N : ℕ} {r : β → Line}
  {F : Finset ℤ} {a : ℤ → ℂ}

theorem adapt (hf : ∀ i∈U,0<n i)
    (h : Nonprincipal U n w N Q A) (g : Slow U n w N Q D)
    (ha : 0≤A) (hd : 0≤D) (hn : 0<N) (hp : 0≤P) (hy : 0<Y)
    (hc : ∀ j∈V,((r j).q:ℝ)≤Q)
    (hr : ∑ j∈V, ‖(r j).z‖≤ R) (hz : ∑ j∈V, ‖share (r j)‖≤ Z)
    (hm : 0<M) (hh : Diffuse U (actual V r w n) (time n Y) N M B) :
    Diffuse U (actual V r w n) (time n Y) N P
      ((4/M)*(R*A)+Z*(P*D*Single.totalToll (finer N))+B) := by
  intro F a hb hw
  obtain ⟨S,hs,ht,hl⟩ := peel hm hw.1
  have he (x : ℝ) : poly F a x = poly (F\S) a x + poly S a x := (sum_sdiff hs).symm
  simp_rw [he,mul_add,sum_add_distrib]
  refine (norm_add_le ..).trans (add_le_add ?_ (hh _ _ (fun _ hi => hb _ (hs hi)) ht))
  exact cheap hf h g ha hd hn hp hy hc hr hz
    (fun _ hi => hb _ (sdiff_subset hi)) (sub_budget sdiff_subset hw) hl

theorem easy (hf : ∀ i∈U,0<n i)
    (h : Nonprincipal U n w N Q A) (g : Slow U n w N Q D)
    (ha : 0≤A) (hd : 0≤D) (hn : 0<N) (hp : 0≤P) (hy : 0<Y)
    (hc : ∀ j∈V,((r j).q:ℝ)≤Q)
    (hr : ∑ j∈V, ‖(r j).z‖≤ R) (hz : ∑ j∈V, ‖share (r j)‖≤ Z)
    (hm : 0<M) :
    Diffuse U (actual V r w n) (time n Y) N P
      ((4/M+5*(N:ℝ)*M)*(R*A)+Z*(P*D*Single.totalToll (finer N))) := by
  intro F a hb hw
  obtain ⟨S,hs,ht,hl⟩ := peel hm hw.1
  apply cheap hf h g ha hd hn hp hy hc hr hz hb hw
  rw [←sum_sdiff hs]
  refine add_le_add hl ?_
  have he : (S.card:ℝ) ≤ 5*N := by exact_mod_cast (card_le_card hs).trans (band_card hn hb)
  apply le_trans (sum_le_card_nsmul S _ M ht.max)
  rw [nsmul_eq_mul]
  gcongr

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimePolish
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
  {C d u b : ℝ} {Q Y Z R P B D A : ι → ℝ} {N H l t : ι → ℕ}

def Saves (s : Scale ι) (U : ι → Finset α) (V : ι → Finset β)
    (r : ι → β → Line) (w : ι → α → ℂ) (n : ι → α → ℕ)
    (Y : ι → ℝ) (N : ι → ℕ) (P : ι → ℝ) :=
  ∃ (b : ℝ) (B : ι → ℝ), b<1 ∧ Rate s B b ∧
    ∀ᶠ i in s.l, Diffuse (U i) (actual (V i) (r i) (w i) (n i))
      (time (n i) (Y i)) (N i) (P i) (B i)

structure Cuts (s : Scale ι) (U : ι → Finset α) (V : ι → Finset β)
    (r : ι → β → Line) (w : ι → α → ℂ) (n : ι → α → ℕ)
    (Y : ι → ℝ) (N : ι → ℕ) (P Q A D R Z : ι → ℝ) (d u : ℝ) : Prop where
  index : Count s N (1/3)
  level : Rate s R d
  cheap : Rate s Z 0
  peak : Rate s P (-u)
  twist : Rate s A (1/2)
  slow : Rate s D 1
  pos : ∀ᶠ i in s.l,0<Y i
  access : ∀ᶠ i in s.l,(∀ j∈U i,0<n i j) ∧
        Nonprincipal (U i) (n i) (w i) (N i) (Q i) (A i) ∧
        Slow (U i) (n i) (w i) (N i) (Q i) (D i)
  cap : ∀ᶠ i in s.l,∀ j∈V i,((r i j).q:ℝ)≤Q i
  mass : ∀ᶠ i in s.l,(∑ j∈V i, ‖(r i j).z‖)≤R i
  share : ∀ᶠ i in s.l,(∑ j∈V i, ‖share (r i j)‖)≤Z i

theorem polish (h : Cuts s U V r w n Y N P Q A D R Z d u) (hu : 0<u)
    (ht : 1/3≤d → ∃ (e : ℝ),0<e ∧ e+d<1/2 ∧
      Saves s U V r w n Y N (fun i => s.X i ^ (-e))) :
    Saves s U V r w n Y N P := by
  have hL : Rate s (fun i => Single.totalToll (finer (N i))) 0 :=
    ((s.fixed zero_lt_one).add ((fine_rate h.index).1.harmonic.smul
      (by norm_num : (0:ℝ)<40))).adjust (max_self _)
  have hc := h.cheap.mul ((h.peak.mul h.slow).mul hL)
  have h₀ := h.level.mul h.twist
  have hf := s.fixed (by norm_num : (0:ℝ)<4)
  by_cases hd : 1/3≤d
  · obtain ⟨e,he,hed,b,B,hb,hB,hg⟩ := ht hd
    have hm := s.rpower (-e)
    have hr := ((((hf.div hm).mul h₀).add hc).add hB)
    refine ⟨_,_,max_lt (max_lt (by linarith) (by linarith)) hb,hr,?_⟩
    filter_upwards [h.access,h.twist.pos,h.slow.pos,h.index.pos,h.peak.pos,h.pos,
      h.cap,h.mass,h.share,hm.pos,hg] with i ha h₁ h₂ hn hp hy hh hr hz hm hg
    exact adapt ha.1 ha.2.1 ha.2.2 h₁.le h₂.le hn hp.le hy hh hr hz hm hg
  · have hm := s.rpower (-(1/6))
    have hv := (h.index.rate.smul (by norm_num : (0:ℝ)<5)).mul hm
    have hl := ((hf.div hm).add hv).adjust (show max (0- -(1/6:ℝ)) (1/3+ -(1/6)) = 1/6 by norm_num)
    have hr := (hl.mul h₀).add hc
    refine ⟨_,_,?_,hr,?_⟩
    · exact max_lt (by linarith) (by linarith)
    filter_upwards [h.access,h.twist.pos,h.slow.pos,h.index.pos,h.peak.pos,h.pos,
      h.cap,h.mass,h.share,hm.pos] with i ha h₁ h₂ hn hp hy hh hr hz hm
    exact easy ha.1 ha.2.1 ha.2.2 h₁.le h₂.le hn hp.le hy hh hr hz hm

end Prime

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.UltraSave
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real

variable {ι : Type*} {s : Scale ι} {p : ι → ℝ → Prop}

def Economy (s : Scale ι) (p : ι → ℝ → Prop) :=
  ∃ (b : ℝ) (B : ι → ℝ), b<1 ∧ Rate s B b ∧ ∀ᶠ i in s.l, p i (B i)

theorem Economy.of_ultra {s : Scale ℕ} {p : ℕ → ℝ → Prop}
    (hs : s.l=atTop) (hm : ∀ i x y,x≤y → p i x → p i y)
    (h : ∀ t : Scale ℕ, t.Ultra → t.Finer s → Economy t p) :
    Economy s p := by
  by_contra hc
  let a := fun n : ℕ => 1-1/((n:ℝ)+1)
  have ha : Tendsto a atTop (𝓝 1) := by
    have hq : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
    simpa [a] using hq.const_sub 1
  have hf (n : ℕ) : ∃ i : ℕ,n≤ i ∧ ¬p i (s.X i ^ (a n)) := by
    have ht : ¬∀ᶠ i in s.l,p i (s.X i ^ (a n)) :=
      fun hg => hc ⟨a n,_,sub_lt_self _ (by positivity),s.rpower _,hg⟩
    rw [hs,not_eventually,frequently_atTop] at ht
    exact ht n
  choose f hf hg using hf
  have hz : Tendsto f atTop s.l := hs.symm ▸ (tendsto_atTop_mono hf tendsto_id)
  let u := Ultrafilter.map f (Ultrafilter.of atTop)
  have hu : (↑u:Filter ℕ)≤ s.l := by
    rw [show u = _ from rfl,Ultrafilter.coe_map]
    exact (Filter.map_mono (Ultrafilter.of_le _)).trans hz
  let t : Scale ℕ := ⟨u,s.X,s.big.mono_left hu⟩
  obtain ⟨b,B,hb,hB,he⟩ := h t ⟨u,rfl⟩ ⟨rfl,hu⟩
  let c := (1+b)/2
  have hk := (he.and (hB.lt (t.rpower c) (by unfold c; linarith))).and t.high
  change ∀ᶠ i in (↑(Ultrafilter.map f (Ultrafilter.of atTop)):Filter ℕ), _ at hk
  rw [Ultrafilter.coe_map,eventually_map] at hk
  have ht := (ha.eventually (lt_mem_nhds (show c<1 by unfold c;linarith))).filter_mono
    (Ultrafilter.of_le (atTop:Filter ℕ))
  obtain ⟨n,⟨⟨hn,hj⟩,hl⟩,hi⟩ := (hk.and ht).exists
  exact hg n (hm _ _ _ (hj.le.trans (rpow_le_rpow_of_exponent_le hl.le (le_of_lt hi))) hn)


end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.UltraChoice
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real

variable {ι α : Type*} {s : Scale ι} {p : ι → ℝ → Prop}
    {U : ι → Finset α} {q : ι → α → ℝ → Prop}

theorem Economy.worst {S : Finset α} {r : α → ℝ → Prop}
    (hs : S.Nonempty) (hr : ∀ j x y,x≤y → r j x → r j y) :
    ∃ i∈S,∀ x,r i x → ∀ j∈S,r j x := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert i S hi ih =>
    by_cases h : S.Nonempty
    · obtain ⟨j,hj,hk⟩ := ih h
      by_cases hl : ∀ x,r i x → r j x
      · refine ⟨i,mem_insert_self ..,fun x hx y hy => ?_⟩
        rcases mem_insert.mp hy with rfl|hy
        · exact hx
        exact hk x (hl x hx) y hy
      push Not at hl
      obtain ⟨a,ha,hb⟩ := hl
      refine ⟨j,mem_insert_of_mem hj,fun x hx y hy => ?_⟩
      rcases mem_insert.mp hy with rfl|hy
      · exact hr _ _ _ (le_of_not_ge fun h => hb (hr _ _ _ h hx)) ha
      exact hk x hx y hy
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem Economy.every [Nonempty α] (hu : ∀ᶠ i in s.l,(U i).Nonempty)
    (hm : ∀ i j x y,x≤y → q i j x → q i j y)
    (h : ∀ j : ι → α,(∀ᶠ i in s.l,j i∈U i) → Economy s (fun i => q i (j i))) :
    Economy s (fun i x => ∀ j∈U i,q i j x) := by
  have hf (i : ι) : ∃ j : α,(U i).Nonempty → j∈U i ∧ ∀ x,q i j x → ∀ k∈U i,q i k x := by
    by_cases hi : (U i).Nonempty
    · obtain ⟨j,hj,hk⟩ := worst hi (hm i)
      exact ⟨j,fun _ => ⟨hj,hk⟩⟩
    exact ⟨Classical.arbitrary _,fun hh => (hi hh).elim⟩
  choose j hj using hf
  obtain ⟨b,B,hb,hB,he⟩ := h j (hu.mono fun i h => (hj i h).1)
  exact ⟨b,B,hb,hB,(hu.and he).mono fun i h => (hj i h.1).2 _ h.2⟩


end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PrimeGroup
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Prime
open Kernel

variable {α β : Type*} {U : Finset α} {V : Finset β} {n : α → ℕ}
  {w : α → ℂ} {A Q Z P B Y D R M : ℝ} {N : ℕ} {r : β → Line}
  {F : Finset ℤ} {a : ℤ → ℂ}

theorem bound_mono {b : α → ℂ} {x : α → ℝ} (hB : B≤D) (h : Diffuse U b x N P B) :
    Diffuse U b x N P D := fun _ _ hb ha => (h _ _ hb ha).trans hB

theorem combine {γ : Type*} [DecidableEq γ] {G : Finset γ} {k : β → γ} (hk : ∀ j∈V,k j∈G)
    (h : ∀ j∈G, Diffuse U (actual (V.filter fun d => k d=j) r w n) (time n Y) N P B) :
    Diffuse U (actual V r w n) (time n Y) N P (G.card*B) := by
  intro F a hb ha
  have he (i : α) : actual V r w n i =
      ∑ j∈G, actual (V.filter fun d => k d=j) r w n i := by
    simp only [actual,seen,←sum_mul]
    rw [sum_fiberwise_of_maps_to hk]
  simp_rw [he,sum_mul]
  rw [sum_comm]
  apply le_trans (norm_sum_le _ _)
  simpa using (sum_le_card_nsmul G _ B (fun j hj => h j hj F a hb ha))

section Sequence
variable {ι α β : Type*} {s : Scale ι} {U : ι → Finset α} {V : ι → Finset β}
  {n : ι → α → ℕ} {r : ι → β → Line} {w : ι → α → ℂ}
  {C d u b : ℝ} {Q Y Z R P B D A : ι → ℝ} {N H l t : ι → ℕ}

theorem Saves.collect {γ : Type*} [DecidableEq γ] [Nonempty γ] {G : ι → Finset γ} {k : ι → β → γ}
    (hG : Count s (fun i => (G i).card) 0) (hk : ∀ᶠ i in s.l,∀ j∈V i,k i j∈G i)
    (h : ∀ j : ι → γ,(∀ᶠ i in s.l,j i∈G i) →
      Saves s U (fun i => (V i).filter fun d => k i d=j i) r w n Y N P) :
    Saves s U V r w n Y N P := by
  let q := fun i j => Diffuse (U i)
    (actual ((V i).filter fun d => k i d=j) (r i) (w i) (n i)) (time (n i) (Y i)) (N i) (P i)
  have hn : ∀ᶠ i in s.l,(G i).Nonempty := hG.pos.mono fun _ hi => card_pos.mp hi
  obtain ⟨b,B,hb,hB,he⟩ := Economy.every (q:=q) hn (fun _ _ _ _ => bound_mono) h
  refine ⟨_,_,by simpa using hb, hG.rate.mul hB,?_⟩
  filter_upwards [he,hk] with i hv ht using combine ht hv

theorem Saves.ultra {s : Scale ℕ} {U : ℕ → Finset α} {V : ℕ → Finset β}
    {r : ℕ → β → Line} {w : ℕ → α → ℂ} {n : ℕ → α → ℕ} {Y P : ℕ → ℝ}
    {N : ℕ → ℕ} (hs : s.l=atTop)
    (h : ∀ t : Scale ℕ, t.Ultra → t.Finer s → Saves t U V r w n Y N P) :
    Saves s U V r w n Y N P :=
  Economy.of_ultra hs (fun _ _ _ => bound_mono) h
end Sequence

end Prime

end ChenMoving.Mellin
end
end
