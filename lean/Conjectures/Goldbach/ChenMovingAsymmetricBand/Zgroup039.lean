import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup038
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup021

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalBins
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
variable {α : Type*} {U : ι → Finset α} {n : ι → α → ℕ} {f : ι → α → ℂ}
  {M : ι → ℝ}

def bins (D : ℕ) := range (Nat.log 2 D+1)
def group (D : ℕ) (w : ℕ → ℝ) (j : ℕ) :=
  (live D w).filter fun d => Nat.log 2 d=j

section Finite
variable {d D j X Z : ℕ} {w : ℕ → ℝ} {p : Pick}

theorem bin_mem (hd : d∈live D w) : Nat.log 2 d∈bins D :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (mem_filter.mp hd).1).2))

theorem group_sub (j : ℕ) : group D w j ⊆ live D w := filter_subset _ _

theorem group_bounds (hd : d∈group D w j) : 2^j≤d ∧ d<2^j*2 := by
  obtain ⟨hh,rfl⟩ := mem_filter.mp hd
  refine ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt ((mem_Icc.mp (mem_filter.mp hh).1).1)),?_⟩
  simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) d

theorem group_mass (h : Chosen p X Z D w) (σ : Bool) (j : ℕ) :
    ∑ d∈group D w j, ‖(rowAt p σ w d).z‖≤ 4*((2^j:ℕ):ℝ) := by
  have hs : group D w j⊆range (2^j*2) := fun _ hd => mem_range.mpr (group_bounds hd).2
  have hc := card_le_card hs
  rw [card_range] at hc
  have hr : ((group D w j).card:ℝ) ≤ ((2^j:ℕ):ℝ)*2 := by exact_mod_cast hc
  apply (sum_le_card_nsmul _ _ (2:ℝ) (fun _ hd => h.wt σ (group_sub _ hd))).trans
  rw [nsmul_eq_mul]
  linarith
end Finite

variable {J N : ι → ℕ}
theorem bin_rate (hs : s.Ultra) (hd : Count s D d0)
    (hj : ∀ᶠ i in s.l,J i∈bins (D i)) :
    ∃ d : ℝ, 0≤d ∧ d≤d0 ∧ Count s (fun i => 2^(J i)) d := by
  refine hs.between (s.c 1).rate hd.rate ?_ ?_
  · exact Eventually.of_forall fun i => Nat.cast_le.mpr (Nat.one_le_pow _ _ (by decide))
  filter_upwards [hj,hd.pos] with i hi hD
  apply Nat.cast_le.mpr
  have hl : J i ≤ Nat.log 2 (D i) := Nat.le_of_lt_succ (mem_range.mp hi)
  exact (Nat.pow_le_pow_right (by decide : 0<2) hl).trans (Nat.pow_log_le_self _ hD.ne')

end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalSlice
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
variable {α : Type*} {U : ι → Finset α} {n : ι → α → ℕ} {f : ι → α → ℂ}
  {M : ι → ℝ}
variable {J N : ι → ℕ} {Q : ι → ℝ}

def Short (s : Scale ι) (X D : ι → ℕ) (P : ι → Pick) (W : ι → ℕ → ℝ)
    (σ : Bool) (U : ι → Finset α) (n : ι → α → ℕ) (f : ι → α → ℂ) :=
    ∀ (J N : ι → ℕ) (d : ℝ), Count s N (1/3) → (∀ᶠ i in s.l,J i∈bins (D i)) →
      Count s (fun i => 2^(J i)) d → 1/3≤d → d≤d0 →
      ∃ e : ℝ, 0<e ∧ e+d<1/2 ∧
        Prime.Saves s U (fun i => group (D i) (W i) (J i)) (fun i => rowAt (P i) σ (W i))
          f n (fun i => loc (X i)) N (fun i => s.X i ^ (-e))

theorem sliced (hs : s.Ultra) (h : ScaleData s X H Z D) (ha : Allowed s X Z D P W)
    (hr : Prime.Regular s U n f (fun i => 3*(X i:ℝ)))
    (ht : Short s X D P W σ U n f) (hN : Count s N (1/3)) (hu : 0<u) :
    Prime.Saves s U (fun i => live (D i) (W i)) (fun i => rowAt (P i) σ (W i))
      f n (fun i => loc (X i)) N (fun i => s.X i ^ (-u)) := by
  obtain ⟨A,E,hA,hE,hf⟩ := hr N hN
  have hb : Count s (fun i => (bins (D i)).card) 0 := by
    simp only [bins,card_range]
    exact h.divisor.log2 1
  have hk : ∀ᶠ i in s.l,∀ j∈live (D i) (W i), Nat.log 2 j∈bins (D i) :=
    Eventually.of_forall fun _ _ => bin_mem
  refine Prime.Saves.collect (G:=fun i => bins (D i)) (k:=fun _ => Nat.log 2) hb hk ?_
  intro J hJ
  obtain ⟨d,_,hd,hj⟩ := bin_rate hs h.divisor hJ
  have hz : Rate s (fun i => totalShare (D i)) 0 :=
    ((h.divisor.harmonic.pow 2).smul (show (0:ℝ)<2 by norm_num)).adjust (mul_zero _)
  have hw := hj.rate.smul (by norm_num : (0:ℝ)<4)
  let V := fun i => group (D i) (W i) (J i)
  let r := fun i => rowAt (P i) σ (W i)
  have h₁ : ∀ᶠ i in s.l, ∀ j∈V i,((r i j).q:ℝ)≤3*X i := by
    filter_upwards [ha] with i hi j hh
    have he := hi.room σ (group_sub (J i) hh)
    exact_mod_cast (show (rowAt (P i) σ (W i) j).q≤3*X i by omega)
  have h₂ : ∀ᶠ i in s.l,(∑ j∈V i, ‖(r i j).z‖) ≤ 4*((2^(J i):ℕ):ℝ) :=
    ha.mono fun i hi => group_mass hi σ (J i)
  have h₃ : ∀ᶠ i in s.l,(∑ j∈V i, ‖Prime.share (r i j)‖)≤totalShare (D i) := by
    filter_upwards [ha] with i hi
    exact (sum_le_sum_of_subset_of_nonneg (group_sub (D:=D i) (w:=W i) (J i))
      (fun _ _ _ => norm_nonneg _)).trans (hi.small σ)
  have h₄ : ∀ᶠ i in s.l,0<loc (X i) := h.n.rate.pos.mono fun _ hi => div_pos hi (by norm_num)
  have hC : Prime.Cuts s U V r f n (fun i => loc (X i)) N
      (fun i => s.X i ^ (-u)) (fun i => 3*(X i:ℝ)) A E (fun i => 4*((2^(J i):ℕ):ℝ))
      (fun i => totalShare (D i)) d u := ⟨hN,hw,hz,s.rpower (-u),hA,hE,h₄,hf,h₁,h₂,h₃⟩
  exact Prime.polish hC hu
    (fun hd' => ht J N d hN hJ hj hd' hd)

end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LocalReduce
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
variable {α : Type*} {U : ι → Finset α} {n : ι → α → ℕ} {f : ι → α → ℂ}
  {M : ι → ℝ}
variable {J N : ι → ℕ} {Q : ι → ℝ}
theorem ScaleData.finer {t : Scale ι} (h : ScaleData s X H Z D) (ht : t.Finer s) :
    ScaleData t X H Z D :=
  ⟨fun i => by rw [ht.base,h.base], h.range.filter_mono ht.le,
    h.length.restrict ht,h.presieve.restrict ht,h.level⟩

def Few (s : Scale ι) (X Z D : ι → ℕ) (W : ι → ℕ → ℝ) :=
  ∀ (P : ι → Pick) (l t : ι → ℕ), Allowed s X Z D P W →
    (∀ᶠ i in s.l,Band (X i) (l i) (t i)) →
    Short s X D P W false (fun i => Ioc (l i) (t i)) (fun _ => id) (fun _ => Prime.mangoldt)

def Cubes (s : Scale ι) (X Z D : ι → ℕ) (W : ι → ℕ → ℝ) :=
  ∀ (P : ι → Pick) (a c : ι → Face),Allowed s X Z D P W →
    (∀ᶠ i in s.l,Narrow (X i) (D i) (a i) (c i)) →
    Short s X D P W true (fun i => Prime.block (a i) (c i)) (fun _ => Prime.item) (fun _ _ => 1)

variable {s : Scale ℕ} {X H D Z : ℕ → ℕ} {W : ℕ → ℕ → ℝ} {P : ℕ → Pick}
  {U : ℕ → Finset α} {n : ℕ → α → ℕ} {f : ℕ → α → ℂ}

theorem reduced (hs : s.l=atTop) (h : ScaleData s X H Z D) (ha : Allowed s X Z D P W)
    (ht : ∀ t : Scale ℕ,t.Ultra → t.Finer s →
        (Prime.Regular t U n f (fun i => 3*(X i:ℝ))) ∧ Short t X D P W σ U n f) :
    Diffuse s X D P W σ U n f := by
  intro N hn
  let u : ℝ := 1/10000
  have hu : 0<u := by norm_num [u]
  have he : d0+u<1/2 := by norm_num [d0,u]
  obtain ⟨b,B,hb,hB,hg⟩ := Prime.Saves.ultra (U:=U) (V:=fun i => live (D i) (W i))
    (r:=fun i => rowAt (P i) σ (W i)) (w:=f) (n:=n) (Y:=fun i => loc (X i))
    (N:=N) (P:=fun i => s.X i ^ (-u)) hs (by
      intro t hu' ht'
      obtain ⟨hr,hd⟩ := ht t hu' ht'
      rw [←ht'.base]
      exact sliced hu' (h.finer ht') (ha.filter_mono ht'.le) hr hd (hn.restrict ht') hu)
  exact ⟨u,b,_,_,hu,he,hb,s.rpower _,hB,hg⟩
theorem reduce_direct (hs : s.l=atTop) (h : ScaleData s X H Z D)
    (ht : ∀ t : Scale ℕ,t.Ultra → t.Finer s → Few t X Z D W) :
    Need s X Z D W := by
  intro P l v ha hb
  refine reduced hs h ha ?_
  intro t hu ht'
  have hb' := hb.filter_mono ht'.le
  refine ⟨?_,ht t hu ht' P l v (ha.filter_mono ht'.le) hb'⟩
  apply Prime.vM_regular ((h.finer ht').n.rate.smul (by norm_num : (0:ℝ)<3))
  filter_upwards [hb'] with i hi
  exact ⟨hi.1,hi.2.1,hi.2.2.1,by have := hi.2.2.2.2;exact_mod_cast (show v i≤3*X i by omega)⟩

theorem reduce_triple (hs : s.l=atTop) (h : ScaleData s X H Z D)
    (ht : ∀ t : Scale ℕ,t.Ultra → t.Finer s → Cubes t X Z D W) :
    Want s X Z D W := by
  intro P a c ha hb
  refine reduced hs h ha ?_
  intro t hu ht'
  have hb' := hb.filter_mono ht'.le
  refine ⟨?_,ht t hu ht' P a c (ha.filter_mono ht'.le) hb'⟩
  apply Prime.tuple_regular (y:=a) (by decide : 0<3)
    ((h.finer ht').n.rate.smul (by norm_num : (0:ℝ)<3))
  filter_upwards [hb'] with i hi
  refine ⟨fun j => ⟨(hi.floor j).1,by linarith only [hi.front j,hi.pos j],le_rfl,
    (hi.valid j).1,(hi.valid j).2.trans (mul_le_mul_of_nonneg_right (by norm_num [ratio])
    (hi.pos j))⟩,hi.prod_bound⟩

structure SmallTests (s : Scale ℕ) (X Z D : ℕ → ℕ) : Prop where
  direct : Few s X Z D (fun i => mix (D i) (Z i))
  cushion : Few s X Z D (fun i => Tw.cushion (D i) (Z i))
  triple : Cubes s X Z D (fun i => coefficients (row (D i)) true (Z i))

theorem reduce (ht : ∀ {s : Scale ℕ} {X H Z D : ℕ → ℕ}, s.Ultra →
    ScaleData s X H Z D → SmallTests s X Z D) :
    ChenMoving.claim := by
  apply transfer
  intro s X H Z D hs h
  exact ⟨reduce_direct hs h (fun t hu hf => (ht hu (h.finer hf)).direct),
    reduce_direct hs h (fun t hu hf => (ht hu (h.finer hf)).cushion),
    reduce_triple hs h (fun t hu hf => (ht hu (h.finer hf)).triple)⟩

end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleBasic
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {Z t : ℝ} {i j J : ℕ} {m : ℤ} {a : ℤ → ℂ} {F : Finset ℤ} {S : Finset ℕ} {h δ A P : ℝ} {N : ℕ}

theorem low_block {l r : ℕ} {z : ℝ} (x : ℝ) (hz : 0<z) (hr : z*r≤1)
    (hh : 0<h) (he : h*N=2*π) (ha : Budget F A P a) (hp : 0≤P)
    (hb : band F h) (hw : band F z) :
    z*‖∑ j∈Ico l r,poly F a (x+move z j)‖ ≤ P*totalToll N := by
  unfold poly
  rw [sum_comm]
  simp_rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) hz.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_toll hh he hb) hp)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro m hm
  rw [norm_mul,mul_left_comm]
  exact mul_le_mul (ha.max m hm) (low_wave x hz (hw m hm) hr l) (by positivity) hp

variable {U : Finset Dot} {r : Ranges} {H N : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : ℕ → ℕ → ℕ → ℂ} {M : ℝ}

def lowPrice (r : Ranges) (A P : ℝ) (N : ℕ) :=
  ((r.y*tau (r.y+2)^4:ℕ):ℝ)*(A*(P*totalToll N))/r.span

theorem low_sum (g : Geo r X r.span A) (hr : ∀ p∈U,r.InRow 0 p)
    (ht : H≤r.m₁) (ho : ∀ p∈U,p.r.Coprime 2)
    (hs : Dot.Slide U (2^r.depth) H r.m₁) (hw : ∀ p∈U,‖wt w p‖≤1)
    (hh : 0<h) (he : h*N=2*π) (hp : 0<r.hi) (hm : r.hi≤r.m₀)
    (ha : Budget F M P a) (hp' : 0≤P) (hb : band F h) (hl : band F r.span) :
    (2:ℝ)^r.depth*‖sumOn U H F a X w‖≤lowPrice r A P N := by
  have h := envelope g.xp hr ht hs hw F a
  push_cast at h
  have hz := g.zp
  have h₀ := zero_lt_one.trans_le g.amp
  apply h.trans
  rw [lowPrice,le_div_iff₀ hz,mul_comm,window,mul_sum]
  have hn : 0≤totalToll N := by unfold totalToll harmonic; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Ranges.count hr ho (tau_bound _))) (by positivity))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p hu
  obtain ⟨hz',hs',hlo⟩ := g.z (hr p hu)
  have hh' := Ranges.span_le hp hm
  have hcut := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Dot.cutoff_le (2^r.depth) r.m₁ p))
    hz.le).trans hh'
  have hr' := (mul_le_mul_of_nonneg_right hs'.le (Nat.cast_nonneg _)).trans hcut
  apply (mul_le_mul_of_nonneg_right hlo (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (low_block (l:=Dot.cutoff (2^r.depth) H p) (log (p.chart X 0).x)
      hz' hr' hh he ha hp' hb (fun m h => (mul_le_mul_of_nonneg_right
        hs'.le (abs_nonneg _)).trans (hl m h))) h₀.le

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleFinite
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {U : Finset Dot} {r : Ranges} {H N : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : ℕ → ℕ → ℕ → ℂ} {E M : ℝ}

def Fee (r : Ranges) (N : ℕ) (A h M E : ℝ) :=
  Thin r (tolerance A h) ∧ (volume r A h:ℝ)*
    totalPrice h (r.span/N) N r.depth M r.span ≤ ((2:ℝ)^r.depth*E)^2

theorem budget_mono {F' : Finset ℤ} (ha : Budget F M P a) (hf : F'⊆F) :
    Budget F' M P a :=
  ⟨(sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => sq_nonneg _)).trans ha.l2,
    fun _ hn => ha.max _ (hf hn)⟩

theorem split (U : Finset Dot) (H : ℕ) (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ)
    (w : ℕ → ℕ → ℕ → ℂ) (Q : ℤ → Prop) :
    sumOn U H F a X w = sumOn U H (F.filter Q) a X w +
      sumOn U H (F.filter (fun m => ¬Q m)) a X w := by
  rw [sumOn,sumOn,sumOn,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [←mul_add]
  exact congrArg _ (sum_filter_add_sum_filter_not F Q _).symm

theorem finite (g : Geo r X r.span A) (hr : ∀ p∈U,r.InRow 0 p)
    (ht : H≤r.m₁) (ho : ∀ p∈U,p.r.Coprime 2)
    (hs : Dot.Slide U (2^r.depth) H r.m₁) (hw : ∀ p∈U,‖wt w p‖≤1)
    (hn : 0<N) (hh : 0<h) (he : h*N=2*π) (hp : 0<r.hi) (hm : r.hi≤r.m₀)
    (ha : Budget F M P a) (hp' : 0≤P) (hb : band F h)
    (hE : 0≤E) (hc : r.span≤h ∨ Fee r N A h M E)
    (hl : lowPrice r A P N≤(2:ℝ)^r.depth*E) :
    ‖sumOn U H F a X w‖≤E+E := by
  have low (G : Finset ℤ) (hG : G⊆F) (hv : band G r.span) :
      ‖sumOn U H G a X w‖≤E := by
    apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^r.depth by positivity)
    exact (low_sum g hr ht ho hs hw hh he hp hm (budget_mono ha hG) hp'
      (fun m h => hb m (hG h)) hv).trans hl
  rcases hc with hle|⟨hthin,hcost⟩
  · exact (low F (Subset.refl F) fun m h => (mul_le_mul_of_nonneg_right
      hle (abs_nonneg _)).trans (hb m h)).trans (le_add_of_nonneg_right hE)
  let Q := fun m : ℤ => r.span*|(m:ℝ)|≤1
  rw [split U H F a X w Q]
  apply le_trans (norm_add_le _ _)
  exact add_le_add (low _ (filter_subset Q F) (fun m h => (mem_filter.mp h).2))
    (high_estimate g hr ht ho hs hw hn hh he hp hm (fun m h => (not_le.mp
      (show ¬r.span*|(m:ℝ)|≤1 from (mem_filter.mp h).2)).le)
      (budget_mono ha (filter_subset _ _)) (fun m h => hb _ (mem_filter.mp h).1)
      hthin hE hcost)

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleSieve
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {U : Finset Dot} {r : Ranges} {H N : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : ℕ → ℕ → ℕ → ℂ} {V : Finset Hit}
  {M E : ℝ} {f : ℕ → ℕ → ℕ → Prop}

def dup (p : Hit) : Dot := ⟨p.m,p.n,p.r,p.s,p.s⟩

theorem total_eq (hf : Hit.Family V H r.m₁ f) (hrow : Dot.Rows U 0 r.m₀ r.m₁ (Hit.same 0 f))
    (hr : ∀ p∈U,r.InRow 0 p) (hu : Bal.Unit r) (hm : r.m₀≤H)
    (ho : ∀ n r s, f n r s → r.Coprime 2) (F : Finset ℤ) (a : ℤ → ℂ)
    (X : ℝ) (w : ℕ → ℕ → ℕ → ℂ) :
    Hit.total V F a X w (fun _ => 1)=sumOn U H F a X w := by
  refine sum_bij' (fun p _ => dup p) (fun p _ => Ranges.proj p) ?_ ?_
    (fun _ _ => rfl) ?_ (fun p _ => one_mul _)
  · intro p hp
    obtain ⟨hq,hl,ht,h₁,h₂,h₃,h₄,_,hd⟩ := (hf p).mp hp
    refine mem_filter.mpr ⟨(hrow _).mpr ⟨⟨hq,?_⟩,hm.trans_lt hl,ht,
      h₁,h₂,h₃,h₄,h₄,hd,?_⟩,hl⟩
    · simpa [dup] using hq
    · simpa [dup,Dot.v,Hit.den] using hd
  · intro p hp
    obtain ⟨hh,hl⟩ := mem_filter.mp hp
    obtain ⟨⟨ha,_⟩,_,ht,g⟩ := (hrow p).mp hh
    exact (hf _).mpr ⟨ha,hl,ht,g.m,g.n,g.r,g.s,
      Hit.cop (ho _ _ _ ha) (dvd_trans (dvd_mul_right ..) g.left),g.left⟩
  · intro p hp
    have g := hu.flat (hr _ (mem_filter.mp hp).1)
    exact Dot.ext rfl rfl rfl rfl (g.1.trans g.2.symm)

def Saving (r : Ranges) (H : ℕ) (X h M P E : ℝ) :=
  ∀ (U : Finset Hit) (F : Finset ℤ) (a : ℤ → ℂ) (w : ℕ → ℕ → ℕ → ℂ)
      (f : ℕ → ℕ → ℕ → Prop),
    r.Encloses f → Hit.Family U H r.m₁ f → (∀ n r s, f n r s → r.Coprime 2) →
    H≤r.m₁ → (∀ n r s,f n r s → ‖w n r s‖≤1) → band F h → Budget F M P a →
    ‖Hit.total U F a X w (fun _ => 1)‖ ≤ E

theorem sieve {b Y : ℝ} (g : Geo r X r.span A) (hloc : 2*r.m₀≤H)
    (hn : 0<N) (hh : 0<h) (he : h*N=2*π) (hp : 0<r.hi) (hm : r.hi≤r.m₀)
    (hp' : 0≤P) (hb : h≤b) (hE : 0≤E) (hc : r.span≤h ∨ Fee r N A h M E)
    (hl : lowPrice r A P N≤(2:ℝ)^r.depth*E) (hy : E+E≤Y) :
    Saving r H X b M P Y := by
  intro U F a w f hen hf ho ht hw hw' ha
  obtain ⟨V,hv,hr⟩ := hen.rows 0
  rw [total_eq hf hv hr g.unit (by omega) ho]
  have hj (p) (h : p∈V) : r.m₀+p.step*2^r.depth≤H := by
    have h₀ := (Nat.mul_le_mul_right _ (hr p h).rstep).trans (Ranges.shifts hp hm)
    omega
  apply le_trans _ hy
  exact finite g hr ht (fun p h => ho _ _ _ ((hv p).mp h).1.1) (hv.canSlide hj)
    (fun p h => hw _ _ _ ((hv p).mp h).1.1) hn hh he hp hm ha hp'
    (fun m h => (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans (hw' m h)) hE hc hl

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleForm
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ} {w : ι → ℝ}

variable {ι : Type*}

structure Form (s : Scale ι) (r : ι → Ranges) (b d : ℝ) : Prop where
  m₀ : Count s (fun i => (r i).m₀) (1-b)
  m₁ : Count s (fun i => (r i).m₁) (1-b)
  n₀ : Count s (fun i => (r i).n₀) b
  n₁ : Count s (fun i => (r i).n₁) b
  r₀ : Count s (fun i => (r i).r₀) d
  r₁ : Count s (fun i => (r i).r₁) d
  simple : ∀ᶠ i in s.l,Bal.Unit (r i)
  low : 1/3 ≤ d
  du : d<1/2
  bottom : 0≤b
  high : b<1/2

namespace Form
theorem s₀ (hr : Form s r b d) : Count s (fun i => (r i).s₀) 0 :=
  (s.c 1).equiv (hr.simple.mono fun _ hu => hu.l.symm)
theorem s₁ (hr : Form s r b d) : Count s (fun i => (r i).s₁) 0 :=
  (s.c 1).equiv (hr.simple.mono fun _ hu => hu.h.symm)
theorem y (hr : Form s r b d) : Count s (fun i => (r i).y) 1 :=
  (hr.m₁.mul hr.n₁).adjust (by ring)
theorem lo (hr : Form s r b d) : Count s (fun i => (r i).lo) d :=
  ((hr.r₀.mul hr.s₀).mul hr.s₀).adjust (by ring)
theorem hi (hr : Form s r b d) : Count s (fun i => (r i).hi) d :=
  ((hr.r₁.mul hr.s₁).mul hr.s₁).adjust (by ring)
theorem depth (hr : Form s r b d) : Count s (fun i => 2^(r i).depth) (1-b-d) :=
  (hr.m₀.div hr.hi (by linarith only [hr.high,hr.du])).dyadic
theorem span (hr : Form s r b d) : Rate s (fun i => (r i).span) (-(1-b-d)) :=
  (hr.hi.rate.div hr.m₀.rate).adjust (by ring)
theorem length (hr : Form s r b d) : Count s (fun i => (r i).length) (1-d) := by
  have h₂ := (s.fixed (by norm_num : (0:ℝ)<2))
  exact (((hr.y.rate.add h₂).div (hr.r₀.rate.mul hr.s₀.rate)).adjust
    (show max (1:ℝ) 0-(d+0)=1-d by norm_num)).integer (by linarith only [hr.high,hr.du])

theorem size_rate (hr : Form s r b d) : Count s (fun i => size (r i)) 1 :=
  ((hr.r₁.mul hr.length).add (hr.n₁.mul hr.m₁)).adjust (by
    rw [max_eq_left (by linarith)];ring)

theorem cell_rate (hr : Form s r b d) :
    Rate s (fun i => Bal.amp (r i) (s.X i) 0) 0 := by
  simp only [Bal.amp,Bal.gapDen,mul_zero,zero_mul,Nat.cast_zero,div_zero,add_zero]
  have hs := ((hr.span.mul hr.m₁.rate).div hr.lo.rate).adjust
    (show -(1-b-d)+(1-b)-d=0 by ring)
  exact (((s.fixed zero_lt_one).add (hr.y.rate.div s.rate)).add hs).adjust (by norm_num)

theorem geometry (hr : Form s r b d)
    (hl : ∀ᶠ i in s.l,(r i).Positioned (H i) (s.X i)) :
    ∀ᶠ i in s.l, Geo (r i) (s.X i) (r i).span (Bal.amp (r i) (s.X i) 0) := by
  filter_upwards [hr.simple,s.rate.pos,hr.span.pos,hr.m₀.pos,hr.n₀.pos,hl,hr.lo.pos]
    with i hu hx hz hm hn he h₀
  refine ⟨hu,hx,hz,hn,Bal.amp_lb _ _ hx,he.low,he.log,?_,?_,?_⟩
  · rw [←div_le_iff₀ hx,Bal.amp]
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_add_of_nonneg_left (by positivity)
  · rw [←div_le_iff₀ (by positivity : 0<((r i).lo:ℝ)),Bal.amp]
    exact le_add_of_nonneg_left (by positivity)
  · rw [Ranges.span,div_mul_cancel₀ _ (by positivity)]
end Form

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleRates
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ} {w : ι → ℝ}

def spread (b d : ℝ) := max b d-min b d

theorem spread_nn (b d : ℝ) : 0≤ spread b d :=
  sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _))

theorem ceil_one (hw : Rate s w b) :
    Count s (fun i => ⌈w i+1⌉₊) (max b 0) := by
  apply (hw.add (s.fixed zero_lt_one)).ceil
  filter_upwards [hw.pos] with i hi using le_add_of_nonneg_left hi.le

namespace Form

theorem lab_rate (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    Count s (fun i => lab (r i) (w i)) (2/3) :=
  ((hr.size_rate.rate.mul hw).integer (by norm_num)).adjust (by norm_num)

theorem det_rate (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    Count s (fun i => det (r i) (w i)) (1/3) :=
  ((hr.size_rate.rate.mul (hw.mul hw)).integer (by norm_num)).adjust (by norm_num)

theorem top_rate (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    Count s (fun i => Bal.top (r i) (w i)) (max b d-1/3) := by
  have hn := ceil_one (hr.n₁.rate.mul hw)
  have hm := Bal.width_count hr.r₁ hw hr.low
  refine (hn.maximum hm).adjust ?_
  rw [←sub_eq_add_neg,max_assoc,max_eq_right (show 0≤d-1/3 by linarith only [hr.low])]
  rcases le_total b d with h|h
  · rw [max_eq_right (by linarith),max_eq_right h]
  · rw [max_eq_left (by linarith),max_eq_left h]

theorem bot_rate (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    Count s (fun i => Bal.bot (r i) (w i)) (2/3-min b d) := by
  refine ((Bal.width_count hr.length hw (by linarith only [hr.du])).maximum
    (Bal.width_count hr.m₁ hw (by linarith only [hr.high]))).adjust ?_
  rcases le_total d b with h|h
  · rw [min_eq_right h,max_eq_left (by linarith)];ring
  · rw [min_eq_left h,max_eq_right (by linarith)];ring

theorem divs_rate (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    Count s (fun i => divs (r i) (w i)) 0 := by
  have hl := hr.lab_rate hw
  have hz := hr.det_rate hw
  have hx := hr.top_rate hw
  have hy := hr.bot_rate hw
  have hk : Count s (fun _ => (2:ℤ).natAbs) 0 := s.c 2
  have hc := (hl.mul (hz.add hl)).add (hz.mul hk)
  have ht := (hx.mul hy).add ((hx.pow 2).mul hk)
  exact (hc.maximum ht).tau_rate
end Form

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleVolume
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ} {w : ι → ℝ}

namespace Form
theorem cost_rate (hr : Form s r b d) (hw : Rate s w (-(1/3))) :
    Count s (fun i => cost (r i) (w i)) (1+spread b d) := by
  have hl := hr.lab_rate hw
  have hz := hr.det_rate hw
  have hx := hr.top_rate hw
  have hy := hr.bot_rate hw
  have hd := hr.divs_rate hw
  have hk : Count s (fun _ => (2:ℤ).natAbs) 0 := s.c 2
  have hp := (s.c 4).mul (s.c (Mat.parallelCost 2))
  have hq := (((hz.log2 2).mul ((hk.mul hx).mul hy)).twice).add (hz.mul (s.c 3))
  have hq' := hq.adjust (show max (0+(0+(max b d-1/3)+(2/3-min b d))) (1/3+0)=1/3+spread b d by
    unfold spread; rw [max_eq_left (by linarith [(min_le_left b d).trans (le_max_left b d)])];ring)
  have ho := (((hp.mul hq').mul (hd.twice.mul (hl.cube (by norm_num)))).twice).adjust
    (show 0+0+(1/3+spread b d)+(0+2/3)=1+spread b d by ring)
  have h₀ := ((s.c 8).mul hd.twice).mul hd.twice
  have h₁ := (hx.log2 2).mul ((s.c 3).mul hr.r₁)
  have hs := ((h₀.mul h₁).mul ((hx.log2 2).mul hy)).adjust
    (show 0+0+0+(0+(0+d))+(0+(2/3-min b d))=2/3+d-min b d by ring)
  exact (ho.add hs).adjust (max_eq_left (by unfold spread;linarith only [le_max_right b d]))


theorem tolerance_rate (hr : Form s r b d) (hh : Rate s h (-(1/3))) :
    Rate s (fun i => tolerance (Bal.amp (r i) (s.X i) 0) (h i)) (-(1/3)) :=
  ((hr.cell_rate.smul (show (0:ℝ)<5 by norm_num)).mul hh).adjust (zero_add _)

theorem count (hr : Form s r b d) :
    Count s (fun i => (r i).y*tau ((r i).y+2)^4) 1 :=
  (hr.y.mul ((hr.y.add (s.c 2)).tau_rate.pow 4)).adjust (by norm_num)

theorem volume_rate (hr : Form s r b d) (hh : Rate s h (-(1/3))) :
    Count s (fun i => volume (r i) (Bal.amp (r i) (s.X i) 0) (h i))
      (1+spread b d) :=
  (hr.count.add (hr.cost_rate (hr.tolerance_rate hh))).adjust
    (max_eq_right (le_add_of_nonneg_right (spread_nn b d)))

theorem toll_rate (hn : Count s N (1/3)) :
    Rate s (fun i => totalToll (N i)) 0 :=
  ((s.fixed zero_lt_one).add (hn.harmonic.smul (show (0:ℝ)<40 by norm_num))).adjust
    (max_self 0)

theorem low_rate (hr : Form s r b d) (hp : Rate s P (-u)) (hn : Count s N (1/3)) :
    Rate s (fun i => lowPrice (r i) (Bal.amp (r i) (s.X i) 0) (P i) (N i))
      (1+ (1-b-d) - u) :=
  ((hr.count.rate.mul (hr.cell_rate.mul (hp.mul (toll_rate hn)))).div hr.span).adjust (by ring)
end Form

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SinglePrice
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ} {w : ι → ℝ}

namespace Form

theorem avg (hr : Form s r b d) :
    Rate s (fun i => (2:ℝ)^(r i).depth) (1-b-d) := by simpa using hr.depth.rate

theorem price_rate (hr : Form s r b d) (hn : Count s N (1/3))
    (hh : Rate s h (-(1/3))) (ha : Rate s A 0) :
    Rate s (fun i => totalPrice (h i) ((r i).span/N i) (N i) (r i).depth
      (A i) (r i).span) (1+(1-b-d)) := by
  have ht : Rate s (fun i => ((r i).depth:ℝ)+1) 0 := by
    simpa only [Nat.log_pow (by decide : 1<2),Nat.cast_add,Nat.cast_one] using
      (hr.depth.log2 1).rate
  have hu := (s.fixed zero_lt_one).add
    (hr.depth.harmonic.smul (show (0:ℝ)<16 by norm_num))
  have hc := ha.smul (show (0:ℝ)<9*(2*π) by positivity)
  have hm := (hn.rate.mul (hc.mul (hr.span.mul hu))).div (hh.mul (hr.span.div hn.rate))
  have hq := (ht.pow 2).mul (s.fixed (by norm_num : (0:ℝ)<4))
  exact ((hm.mul hr.avg).mul hq).adjust (by norm_num;ring)

theorem gain (hr : Form s r b d) (hn : Count s N (1/3))
    (hh : Rate s h (-(1/3))) (ha : Rate s A 0) (he : Rate s E (1-e))
    (hx : e<1/2-max b d) :
    ∀ᶠ i in s.l,(volume (r i) (Bal.amp (r i) (s.X i) 0) (h i):ℝ)*
      totalPrice (h i) ((r i).span/N i) (N i) (r i).depth (A i) (r i).span ≤
      ((2:ℝ)^(r i).depth*E i)^2 := by
  have hl := (hr.volume_rate hh).rate.mul (hr.price_rate hn hh ha)
  apply (hl.lt ((hr.avg.mul he).pow 2) ?_).mono (fun _ h => h.le)
  have hu : min b d+max b d=b+d := min_add_max b d
  unfold spread
  push_cast
  linarith only [hu,hx]
end Form

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleMesh
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
def pad (r : Ranges) (A : ℝ) (N : ℕ) :=
  N+⌈200*A*((r.m₁:ℝ)+r.length)/r.r₀ +1⌉₊

def mesh (r : Ranges) (A : ℝ) (N : ℕ) := 2*π/(pad r A N:ℝ)

theorem pad_bot {r : Ranges} {A : ℝ} (ha : 0<A) (hl : 8≤r.r₀)
    {N : ℕ} (hn : 0<N) :
    2*Bal.bot r (tolerance A (mesh r A N))<r.r₀ := by
  have hr := r.rpos
  have hp : 0<(pad r A N:ℝ) := by unfold pad; positivity
  have hh : 0< mesh r A N := by unfold mesh;positivity
  have hu : 200*A*((r.m₁:ℝ)+r.length)≤(pad r A N:ℝ)*r.r₀ :=
    (div_le_iff₀ (by positivity)).mp ((ceil_large _).trans (Nat.cast_le.mpr (Nat.le_add_left _ N)))
  have hb (n : ℕ) (he : (n:ℝ)≤(r.m₁:ℝ)+r.length) :
      2*Bal.width n (tolerance A (mesh r A N))<r.r₀ := by
    have ht : (n:ℝ)*tolerance A (mesh r A N)≤(r.r₀:ℝ)/4 := by
      rw [tolerance,mesh,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ hp]
      have hy := (mul_le_mul_of_nonneg_left he (show 0≤200*A by positivity)).trans hu
      have hz := mul_le_mul_of_nonneg_left pi_lt_four.le (show 0≤(n:ℝ)*A by positivity)
      linarith only [hy,hz,show 0≤(n:ℝ)*A by positivity]
    have hc := Nat.ceil_lt_add_one (show 0≤(n:ℝ)*tolerance A (mesh r A N)+1 by
      unfold tolerance;positivity)
    have hl' : (8:ℝ)≤r.r₀ := by exact_mod_cast hl
    have hq : 2*(Bal.width n (tolerance A (mesh r A N)):ℝ)<r.r₀ := by
      unfold Bal.width
      linarith only [hc,ht,hl']
    exact_mod_cast hq
  rw [Bal.bot,mul_max_of_nonneg _ _ (by decide : 0≤(2:ℕ))]
  exact max_lt (hb _ (le_add_of_nonneg_left (by positivity)))
    (hb _ (le_add_of_nonneg_right (by positivity)))

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ} {w : ι → ℝ}

theorem Form.pad_rate (hr : Form s r b d) (ha : Rate s A 0) (hn : Count s N (1/3))
    (hbd : 2/3≤b+d) :
    Count s (fun i => pad (r i) (A i) (N i)) (1/3) := by
  have hc := ((ha.smul (by norm_num : (0:ℝ)<200)).mul
    (hr.m₁.rate.add hr.length.rate)).div hr.r₀.rate
  refine (hn.add (ceil_one hc)).adjust (max_eq_left (max_le ?_ (by norm_num)))
  have h : max (1-b) (1-d)≤1/3+d :=
    max_le (by linarith only [hbd]) (by linarith only [hr.low])
  linarith only [h]

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleThin
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ} {w : ι → ℝ}

def power (X : ℝ) (r : Ranges) := Bal.amp r X 0

theorem Form.thin (hr : Form s r b d) (hn : Count s N (1/3))
    (hx : Rate s (fun i => mesh (r i) (power (s.X i) (r i)) (N i)) (-(1/3))) :
    ∀ᶠ i in s.l, Thin (r i) (tolerance (power (s.X i) (r i))
      (mesh (r i) (power (s.X i) (r i)) (N i))) := by
  have hu : max b d < (1:ℝ)/2 := max_lt hr.high hr.du
  have ht : max b d-1/3<d := by linarith only [hu,hr.low]
  have hl := hr.top_rate (hr.tolerance_rate hx)
  have hc := (hr.r₀.mul hr.r₁).le (hr.m₀.mul hr.n₀) (by linarith only [hr.du])
  filter_upwards [hl.le hr.r₁ ht,hl.twice.lt hr.r₀ ht,hc,
    (s.c 8).le hr.r₀ (by linarith only [hr.low]),hr.cell_rate.pos,hn.pos]
    with i ha hb he h₈ hA hp
  refine ⟨ha,?_,he⟩
  rw [mul_max_of_nonneg _ _ (by decide : 0≤(2:ℕ))]
  exact max_lt hb (pad_bot hA h₈ hp)

theorem Form.rate_mesh (hr : Form s r b d) (hn : Count s N (1/3))
    (hbd : 2/3≤b+d) :
    Rate s (fun i => mesh (r i) (power (s.X i) (r i)) (N i)) (-(1/3)) :=
  ((s.fixed (show (0:ℝ)<2*π by positivity)).div (hr.pad_rate hr.cell_rate hn hbd).rate).adjust
    (by norm_num)

theorem Form.high_work (hr : Form s r b d) (hn : Count s N (1/3))
    (hbd : 2/3≤b+d) (ha : Rate s A 0) (he : Rate s E (1-e))
    (hx : e<1/2-max b d) :
    ∀ᶠ i in s.l,Fee (r i) (pad (r i) (power (s.X i) (r i)) (N i)) (power (s.X i) (r i))
      (mesh (r i) (power (s.X i) (r i)) (N i)) (A i) (E i) := by
  have hw := hr.rate_mesh hn hbd
  exact (hr.thin hn hw).and (hr.gain (hr.pad_rate hr.cell_rate hn hbd) hw ha he hx)

end Single

end ChenMoving.Mellin
end
end
