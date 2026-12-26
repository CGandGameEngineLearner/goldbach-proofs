import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup063

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughOrder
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

variable {α : Type*} {U : Finset α} {x y : α → ℕ} {f : α → ℂ} {P : ℝ}

theorem Tested.halve (h : Tested U x y f P) : Tested U (x · /2) (y · /2) f P :=
  fun a b ha hb => h (fun n => a (n/2)) (fun n => b (n/2)) (fun n => ha _) (fun n => hb _)

def takeParity (x y : ℕ) := x % 2=1 ∧ y % 2=0

theorem Tested.parity (h : Tested U x y f P) :
    Tested (U.filter fun i => takeParity (x i) (y i)) x y f P := by
  intro a b ha hb
  have he := h (fun n => if n % 2=1 then a n else 0) (fun n => if n % 2=0 then b n else 0)
    (fun n => by split;exact ha n;simp) (fun n => by split;exact hb n;simp)
  rw [sum_filter]
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl fun i _ => ?_))) he
  by_cases h₁ : x i % 2 = 1 <;> by_cases h₂ : y i % 2 = 0 <;> simp [takeParity,h₁,h₂]

theorem Tested.order (h : Tested U x y f P) {k : ℕ} (hx : ∀ i∈U,x i<2^k) :
    ‖∑ i∈U with x i≤y i,f i‖≤((k:ℝ)+1)*P := by
  induction k generalizing x y with
  | zero =>
    have hu : (U.filter (fun i => x i≤y i))=U := filter_true_of_mem fun i hi => by
      have := hx i hi
      rw [pow_zero] at this
      omega
    rw [hu]
    simpa using h (fun _ => 1) (fun _ => 1) (fun _ => norm_one.le) (fun _ => norm_one.le)
  | succ k ih =>
    have he : (∑ i∈U with x i≤y i,f i) = (∑ i∈U with x i/2≤y i/2,f i) -
        ∑ i∈U.filter (fun i => takeParity (x i) (y i)) with x i/2=y i/2,f i := by
      rw [filter_filter,sum_filter,sum_filter,sum_filter,←sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold takeParity
      split_ifs <;> first | ring1 | omega
    rw [he]
    have hv := ih h.halve (fun i hi => by have := hx i hi;rw [pow_succ] at this;omega)
    apply (norm_sub_le ..).trans
    refine (add_le_add hv (equal_sum h.parity.halve)).trans_eq ?_
    push_cast;ring

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughRange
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

def Strong (s : Scale ι) (c : ι → Chart) (σ : Bool) (d γ : ℝ) :=
  ∀ (D : ι → Rect.Domain) (b : ℝ),γ≤b → b≤d → Shape s D σ b → Tests s c D σ

theorem Strong.test (hg : Strong s c σ d γ) (hc : Live s c σ d u) (ht : Shape s D σ b)
    (hb : γ≤b) (he : b≤1/2) : Tests s c D σ := by
  rcases le_or_gt b d with hl|hl
  · exact hg D b hb hl ht
  · exact hc.level.middle (hc.work ht) hl he hc.small

theorem strip_strong (h : Shape s D false b) (hw : ∀ᶠ i in s.l,Wide (D i) (s.X i))
    (hc : Live s c false d u) (hg : Strong s c false d γ)
    (hγ : 1/3≤γ) (hb : γ≤b) (he : b≤1-γ) (hz : Cheap s z) :
    Strip s c D z := by
  intro j k w hv
  rcases le_or_gt b (1/2) with hi|hi
  · have ht := segment_shape h j k
    exact hc.double ht (hg.test hc ht hb hi) hz hv
  have ht := flip_shape h hw (by linarith) (by linarith)
  have hm : Cheap s fun i => mask (z i) (j i) (k i) := by
    obtain ⟨R,hr,hz⟩ := hz
    refine ⟨_,hr,?_⟩
    filter_upwards [hr.pos,hz] with i hr hz m
    unfold mask
    split
    · exact hz m
    · simpa using hr.le
  apply Packet.exchange (hc.double ht (hg.test hc ht (by linarith) (by linarith)) hv hm)
  exact h.fit.mono fun i hi g => swapped hi.range hi.pos _ _ _ _ _

def Proper (γ : ℝ) (s : Scale ι) (l t : ι → ℕ) (z w : ι → ℕ → ℂ) :=
  ∀ (j : ι → ℕ) (b : ℝ), Count s (fun i => 2^(j i)) b →
    (∀ᶠ i in s.l,active (l i) (t i) (j i) (z i) (w i)) →
      b≤1-γ ∧ (γ≤b ∨ z=(fun _ _ => 1))

theorem piece (hs : s.Ultra) (ht : Window s X l t)
    (hc : Live s c false d u) (hg : Strong s c false d γ) (hγ : 1/3≤γ) (hhγ : γ<1/2) (hw : SizeOn s t w)
    (hz : SizeOn s t z) (hp : Proper γ s l t z w)
    (hj : ∀ᶠ i in s.l,j i∈bins (t i)) :
    Power s c fun i => slice (l i) (t i) (j i) (z i) (w i) := by
  rcases hs.either (fun i => active (l i) (t i) (j i) (z i) (w i)) with ha|ha
  · obtain ⟨b,hb,_,hk⟩ := hs.between (v:=fun i => ↑(2^(j i):ℕ)) (s.c 1).rate ht.ends.2.rate
      (Eventually.of_forall fun i => Nat.cast_le.mpr (Nat.one_le_pow _ _ (by decide))) (by
        filter_upwards [ha] with i hi
        obtain ⟨n,hn,hj,_⟩ := hi
        exact Nat.cast_le.mpr ((log_range hn hj).1.trans (mem_Icc.mp hn).2))
    obtain ⟨he,ha⟩ := hp j b hk ha
    obtain ⟨hd,hh⟩ := ht.build hk.cast (by linarith)
    rcases lt_or_ge b γ with ht|ht
    · have hh := ha.resolve_left ht.not_ge
      subst z
      exact clip hd hc (strip_one hd hc hb (by linarith)) (by linarith) (hz.rows _ _)
          (hw.pin j) l t
    have h₀ := hz.mask
    obtain ⟨B,hB,ht'⟩ := h₀
    have hu := strip_strong hd hh hc hg hγ ht he hz.mask
    apply Packet.exchange (clip hd hc hu (by linarith) ⟨B,hB,
      ht'.mono fun _ hi m _ => hi m⟩ (hw.pin j) l t)
    exact Eventually.of_forall fun _ => crop _ _ _ _ _
  refine ⟨0,_,zero_lt_one,s.fixed zero_lt_one,?_⟩
  filter_upwards [ha] with i hi F a hb ha
  rw [inactive hi];simp
theorem full (hs : s.Ultra) (ht : Window s X l t)
    (hc : Live s c false d u) (hg : Strong s c false d γ) (hγ : 1/3≤γ) (hhγ : γ<1/2) (hw : SizeOn s t w)
    (hz : SizeOn s t z) (hp : Proper γ s l t z w) :
    Power s c fun i => bilinear (l i) (t i) (z i) (w i) := by
  let q := fun i j B => (c i).Has B (slice (l i) (t i) j (z i) (w i))
  have hh : Count s (fun i => (bins (t i)).card) 0 := by
    simp only [bins,card_range]
    exact ht.ends.2.log2 1
  have hn := hh.pos.mono fun i h => card_pos.mp h
  obtain ⟨b,B,hb,hB,hh'⟩ := Economy.every (q:=q) hn (fun _ _ _ _ h hv => has_mono hv h)
    (fun j hj => piece hs ht hc hg hγ hhγ hw hz hp hj)
  refine ⟨_,_,by simpa using hb,hh.rate.mul hB,?_⟩
  filter_upwards [hh'] with i hi F a hf ha
  rw [bilinear_eq,←nsmul_eq_mul]
  exact (norm_sum_le ..).trans (sum_le_card_nsmul _ _ _ (fun j hj => hi _ hj F a hf ha))
end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughChoice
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

variable {ι α : Type*} {s : Scale ι} {t : ι → ℕ}

theorem worst_at [Nonempty α] (t : ℕ) (q : α → ℝ → Prop)
    (hm : ∀ a x y,x≤y → q a x → q a y) :
    ∃ a : α,∀ P : ℝ, 0≤P → P<t → q a P → ∀ b,q b (P+1) := by
  let S := (range (t+1)).filter fun k : ℕ => ∃ a, ¬ q a (k:ℝ)
  by_cases h : S.Nonempty
  · obtain ⟨a,ha⟩ := (mem_filter.mp (max'_mem S h)).2
    refine ⟨a,fun P hp ht hh b => ?_⟩
    by_contra he
    have hw : ⌈P⌉₊∈S := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le.mpr ht.le)),b,?_⟩
      exact fun h => he (hm b _ _ (Nat.ceil_lt_add_one hp).le h)
    exact ha (hm a _ _ ((Nat.le_ceil P).trans (Nat.cast_le.mpr (le_max' S _ hw))) hh)
  · refine ⟨Classical.arbitrary _,fun P hp _ _ b => ?_⟩
    by_contra he
    exact h ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),b,
      fun hh => he (hm b _ _ (by simp;linarith) hh)⟩⟩

theorem throughout [Nonempty α] (ht : Count s t 1) {q : ι → α → ℝ → Prop}
    (hm : ∀ i a x y,x≤y → q i a x → q i a y)
    (h : ∀ a : ι → α,Economy s fun i => q i (a i)) :
    Economy s fun i P => ∀ b,q i b P := by
  choose a ha using fun i => worst_at (t i) (q i) (hm i)
  obtain ⟨b,B,hb,hB,he⟩ := h a
  refine ⟨_,_,max_lt hb zero_lt_one,hB.add (s.fixed zero_lt_one),?_⟩
  filter_upwards [hB.pos,hB.lt ht.rate hb,he] with i hp ht he
  exact ha i _ hp.le ht he

def UnitRows := {a : ℕ → ℂ // ∀ i,‖a i‖≤1}

instance : Nonempty UnitRows := ⟨⟨fun _ => 0,by simp⟩⟩

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughWindow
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
variable {g : ℕ → ℂ}

def square (t : ℕ) := Icc 1 t ×ˢ Icc 1 t
def weight (l t : ℕ) (f g : ℕ → ℂ) :=
  ∑ n∈Ioc l t,f n*g n
def ordered (l t : ℕ) (w g : ℕ → ℂ) :=
  ∑ p∈square t with lead p.1 p.2, w p.1 * gate l t g (p.2*p.1)

theorem divisors (hn : n∈Ioc l t) (F : ℕ → ℕ → ℂ) :
    (∑ a∈(orient l t).filter (fun a => a.1*a.2=n),
      F a.1 a.2*g (a.2*a.1)) = (∑ d∈n.divisors,F d (n/d))*g n := by
  rw [orientation hn,sum_mul]
  refine sum_bij' (fun a _ => a.1) (fun d _ => (d,n/d)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
  · intro a ha
    obtain ⟨hh,h₀⟩ := Nat.mem_divisorsAntidiagonal.mp ha
    exact Nat.mem_divisors.mpr ⟨⟨a.2,hh.symm⟩,h₀⟩
  · intro d hd
    obtain ⟨hh,h₀⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hh,h₀⟩
  · rintro ⟨i,j⟩ ha
    obtain ⟨rfl,h₀⟩ := Nat.mem_divisorsAntidiagonal.mp ha
    simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp h₀).1)]
  · intro a ha
    obtain ⟨he,h₀⟩ := Nat.mem_divisorsAntidiagonal.mp ha
    rw [mul_comm a.2,he,←he,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp
      (he.symm ▸ h₀ : a.1*a.2≠0)).1)]

theorem split_weight (hf : Alternating z f) (hb : 1≤B) (hl : 1≤l) (t : ℕ) (g : ℕ → ℂ) :
    weight l t (value B z f) g =
      bilinear l t (fun _ => 1) (short B f) g + ordered l t (edge B z f) g := by
  let F := fun d m => short B f d + (if lead d m then edge B z f d else 0)
  have hu : ∀ a∈orient l t,a.1*a.2∈Ioc l t := fun _ ha => (mem_filter.mp ha).2
  have he : weight l t (value B z f) g =
      ∑ a∈orient l t,F a.1 a.2*g (a.2*a.1) := by
    rw [←sum_fiberwise_of_maps_to (g:=fun a : ℕ × ℕ => a.1*a.2) hu]
    refine sum_congr rfl fun n hn => ?_
    rw [divisors hn,expand hf hb (hl.trans_lt (mem_Ioc.mp hn).1)]
  rw [he,orient,sum_filter,ordered,square,sum_filter,sum_product,sum_product,bilinear,←sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  simp only [F,gate,mul_comm m d]
  split_ifs <;> ring

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughSelect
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
variable {g : ℕ → ℂ} {P : ℝ}

def back (t m : ℕ) := if m=1 then t else m.minFac
def front (a : UnitRows) (d : ℕ) := a.val d.minFac
def rear (t : ℕ) (a : UnitRows) (m : ℕ) := a.val (back t m)

theorem comparison (h : ∀ a b : UnitRows, ‖bilinear l t (rear t b)
    (fun d => front a d*f d) g‖ ≤ P) :
    ‖ordered l t f g‖ ≤ (((Nat.log 2 t + 1:ℕ):ℝ) + 1)*P := by
  let F := fun p : ℕ × ℕ => f p.1 * gate l t g (p.2*p.1)
  have ht : Tested (square t) (fun p => p.1.minFac) (fun p => back t p.2) F P := by
    intro a b ha hb
    rw [square,sum_product]
    refine le_trans (le_of_eq (congrArg norm ?_)) (h ⟨a,ha⟩ ⟨b,hb⟩)
    refine sum_congr rfl fun d _ => sum_congr rfl fun m _ => ?_
    simp only [F,front,rear]
    ring
  have hl (p : ℕ × ℕ) (hp : p∈square t) : p.1.minFac≤t := by
    obtain ⟨hd,he⟩ := mem_Icc.mp (mem_product.mp hp).1
    exact (Nat.minFac_le hd).trans he
  have he : ((square t).filter fun p => lead p.1 p.2) =
      (square t).filter fun p => p.1.minFac≤back t p.2 := by
    ext p
    rw [mem_filter,mem_filter]
    refine and_congr_right fun hp => ?_
    by_cases hh : p.2=1 <;> simp [lead,back,hh,hl p hp]
  rw [ordered,he]
  exact ht.order (fun i hi => (hl i hi).trans_lt (Nat.lt_pow_succ_log_self (by decide) _))

variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u β γ : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t X B Z : ι → ℕ}
theorem order_power (ht : Count s t 1)
    (hp : ∀ a b : ι → UnitRows,Power s c fun i =>
      bilinear (l i) (t i) (rear (t i) (b i)) (fun n => front (a i) n*w i n)) :
    Power s c fun i => ordered (l i) (t i) (w i) := by
  let q := fun i (p : UnitRows × UnitRows) P =>
    (c i).Has P (bilinear (l i) (t i) (rear (t i) p.2) (fun n => front p.1 n*w i n))
  obtain ⟨b,B,hb,hB,he⟩ := throughout (q:=q) ht
    (fun _ _ _ _ h hv => has_mono hv h) (fun a => hp (fun i => (a i).1) (fun i => (a i).2))
  have h := ((ht.log2 1).rate.add (s.fixed zero_lt_one)).mul hB
  refine ⟨_,_,by simpa using hb,h,?_⟩
  filter_upwards [he] with i hi F a hf ha
  exact comparison (fun a' b' => hi (a',b') F a hf ha)

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughTest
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

theorem short_range (hs : s.Ultra) (hB : Count s B γ) (he : γ≤1/2) :
    Proper γ s l t (fun _ _ => 1) (fun i => short (B i) (w i)) := by
  intro j b hb ha
  refine ⟨le_trans (hs.order hb.rate hB.rate ?_) (by linarith),Or.inr rfl⟩
  filter_upwards [ha] with i h
  obtain ⟨n,hn,hj,he,_⟩ := h
  have hv : n≤B i := by by_contra h;exact he (by simp [short,h])
  exact Nat.cast_le.mpr ((log_range hn hj).1.trans hv)

theorem edge_range (hs : s.Ultra) (hB : Count s B γ)
    (hZ : Count s Z β) (he : γ+β≤1-γ) (a : ι → UnitRows) :
    Proper γ s l t z (fun i n => front (a i) n*edge (B i) (Z i) (w i) n) := by
  intro j b hb ha
  refine ⟨le_trans (hs.order hb.rate (hB.mul hZ).rate ?_) he,
    Or.inl (hs.order hB.rate ((hb.mul (s.c 2)).adjust (add_zero _)).rate ?_)⟩
  · filter_upwards [ha] with i h
    obtain ⟨n,hn,hj,hv,_⟩ := h
    exact Nat.cast_le.mpr ((log_range hn hj).1.trans (edge_le (mul_ne_zero_iff.mp hv).2).2)
  · filter_upwards [ha] with i h
    obtain ⟨n,hn,hj,hv,_⟩ := h
    exact Nat.cast_le.mpr (((edge_le (mul_ne_zero_iff.mp hv).2).1.trans
      (log_range hn hj).2.1).le)

theorem tested (hs : s.Ultra) (ht : Window s X l t)
    (hc : Live s c false d u) (hg : Strong s c false d γ) (hγ : 1/3≤γ) (hhγ : γ<1/2)
    (hB : Count s B γ) (hZ : Count s Z β) (he : γ+β≤1-γ)
    (hw : ∀ i n,‖w i n‖≤1) (ha : ∀ᶠ i in s.l,Alternating (Z i) (w i)) :
    Power s c fun i => weight (l i) (t i) (value (B i) (Z i) (w i)) := by
  have h₁ : Power s c fun i => bilinear (l i) (t i) (fun _ => 1) (short (B i) (w i)) := by
    refine full hs ht hc hg hγ hhγ (unit_cost ?_) (unit_cost (fun _ _ => norm_one.le))
      (short_range hs hB hhγ.le)
    intro i n
    simp only [short];split;exact hw _ _;simp
  have h₂ : Power s c fun i => ordered (l i) (t i) (edge (B i) (Z i) (w i)) := by
    apply order_power ht.ends.2
    intro a b
    refine full hs ht hc hg hγ hhγ (unit_cost ?_) (unit_cost (fun i _ => (b i).2 _))
      (edge_range hs hB hZ he a)
    intro i n
    rw [norm_mul]
    refine mul_le_one₀ ((a i).2 _) (norm_nonneg _) ?_
    unfold edge
    split;exact hw _ _;simp
  obtain ⟨_,_,h₁,h₂₁,h₃⟩ := h₁
  obtain ⟨_,_,h₂,h₂₂,h₄⟩ := h₂
  refine ⟨_,_,max_lt h₁ h₂,h₂₁.add h₂₂,?_⟩
  filter_upwards [h₃,h₄,hB.pos,ht.ends.1.pos,ha] with i ht he hb hl hw F a hf ha
  rw [split_weight hw hb hl]
  exact (norm_add_le ..).trans (add_le_add (ht F a hf ha) (he F a hf ha))

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughKeep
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

def quiet (z n : ℕ) := ∀ p∈n.primeFactors,z<p
def tiny (z n : ℕ) := ∀ p∈n.primeFactors,p≤z
def level (B n : ℕ) := n.primeFactors.filter (·≤B)
def degree (n : ℕ) := n.primeFactors.card
def count (B n : ℕ) := (level B n).card

theorem quiet_iff (hn : 1<n) : quiet z n ↔ z<n.minFac := by
  constructor
  · exact fun h => h _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn.ne',Nat.minFac_dvd _,
      (by omega)⟩)
  · intro h p hp
    exact h.trans_le (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
      (Nat.dvd_of_mem_primeFactors hp))

theorem quiet_mul (hd : d≠0) (hm : m≠0) : quiet z (d*m) ↔ quiet z d ∧ quiet z m := by
  simp [quiet,Nat.primeFactors_mul hd hm,or_imp,forall_and]

def keep (z : ℕ) (mode : Bool) (d : ℕ) : ℂ :=
  if mode=true ∨ tiny z d then muZ d else 0

theorem keep_alt (z : ℕ) (mode : Bool) : Alternating z (keep z mode) := by
  constructor
  · intro p hp hz d hd
    have h : tiny z (p*d) ↔ tiny z d := by
      rw [tiny,(hp.coprime_iff_not_dvd.mpr hd).primeFactors_mul,hp.primeFactors]
      simp [tiny,hz]
    simp only [keep,h,(mu_alt z).neg p hp hz d hd]
    split <;> simp
  · intro p hp hz d hd
    simp [keep,(mu_alt z).square p hp hz d hd]

theorem keep_le (z : ℕ) (mode : Bool) (n : ℕ) : ‖keep z mode n‖≤1 := by
  unfold keep
  split;exact mu_norm n;simp

theorem level_spec (hn : 1<n) (hq : quiet z n) (hb : 1≤B) (hz : B≤z^2) :
    n.divisors.filter (·≤B) = insert 1 (level B n) := by
  ext d
  rw [mem_filter,mem_insert,level,mem_filter]
  constructor
  · rintro ⟨hd,hdb⟩
    by_cases he : d=1
    · exact Or.inl he
    have hm := Nat.pos_of_mem_divisors hd
    have hi : d.Prime := by
      by_contra h
      have hp := hq d.minFac ((Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd)
        (by omega)) (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime he,Nat.minFac_dvd _,hm.ne'⟩))
      exact (pow_lt_pow_left₀ hp (Nat.zero_le z) (by decide : 2≠0)).not_ge
        ((Nat.minFac_sq_le_self hm h).trans (hdb.trans hz))
    exact Or.inr ⟨Nat.mem_primeFactors.mpr ⟨hi,Nat.dvd_of_mem_divisors hd,by omega⟩,hdb⟩
  · rintro (rfl|⟨hp,h⟩)
    · exact ⟨Nat.one_mem_divisors.mpr (by omega),hb⟩
    exact ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,by omega⟩,h⟩

def score (mode : Bool) (a : ℕ) : ℂ := 1+(a:ℂ)*(if mode then -1 else 0)

theorem value_keep (hn : 1<n) (hb : 1≤B) (hz : B≤z^2) (mode : Bool) :
    value B z (keep z mode) n =
      if quiet z n then score mode (count B n) else 0 := by
  simp only [value,←quiet_iff hn]
  split
  · rename_i hq
    have h₁ : 1∉level B n := fun h => (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).ne_one rfl
    simp only [short,←sum_filter,level_spec hn hq hb hz,sum_insert h₁]
    have h₂ : keep z mode 1=1 := by simp [keep,tiny,muZ]
    rw [h₂,score,count,←nsmul_eq_mul,←sum_const]
    refine congrArg (1+·) (sum_congr rfl ?_)
    intro p hp
    have hh := (mem_filter.mp hp).1
    have hi := Nat.prime_of_mem_primeFactors hh
    have ht : ¬tiny z p := fun h => (hq _ hh).not_ge (h _ hi.mem_primeFactors_self)
    simp [keep,ht,muZ,ArithmeticFunction.moebius_apply_prime hi]
  · rfl

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughSlots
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

def middle (B n : ℕ) := n.divisors.filter fun d => B<d ∧ B<n/d
def slots (k a : ℕ) := 2^k-(a+1)-(a+1)

theorem balance_size (hn : 1<n) (hq : quiet z n) (hb : 1≤B) (hz : B≤z^2)
    (ht : B^2<n) (hs : Squarefree n) : (middle B n).card = slots (degree n) (count B n) := by
  have he : n.divisors.card=2^degree n := by
    rw [Nat.card_divisors hs.ne_zero,degree,←prod_const]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
  have ha : (n.divisors.filter (·≤B)).card=count B n+1 := by
    have h₁ : 1∉level B n := fun h => (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).ne_one rfl
    rw [level_spec hn hq hb hz,card_insert_of_notMem h₁,count]
  have hu : (n.divisors.filter fun d => n/d≤B).card=count B n+1 := by
    have h := Nat.sum_div_divisors n (fun d => if d≤B then 1 else 0 : ℕ → ℕ)
    simpa only [←sum_filter,sum_const,smul_eq_mul,mul_one,ha] using h
  have hv : (n.divisors.filter fun d => ¬ d≤B).filter (fun d => n/d≤B) =
      n.divisors.filter (fun d => n/d≤B) := by
    ext d;rw [mem_filter,mem_filter,mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun he => ht.not_ge ?_⟩,h.2⟩⟩
    rw [sq]
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h.1)).symm.le.trans (Nat.mul_le_mul he h.2)
  have h₁ := card_filter_add_card_filter_not (s:=n.divisors) (fun d => d≤B)
  have h₂ := card_filter_add_card_filter_not (s:=n.divisors.filter fun d => ¬d≤B) (fun d => n/d≤B)
  rw [hv,hu,filter_filter] at h₂
  simp only [not_le] at h₁ h₂
  unfold middle slots
  omega

theorem degree_split (h : Squarefree (d*m)) :
    degree (d*m)=degree d+degree m ∧ count B (d*m)=count B d+count B m := by
  have hc := Nat.coprime_of_squarefree_mul h
  have hd := hc.disjoint_primeFactors
  unfold degree count level
  rw [hc.primeFactors_mul,filter_union,card_union_of_disjoint hd,
    card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
  exact ⟨rfl,rfl⟩

theorem count_le (B n : ℕ) : count B n≤degree n := card_filter_le _ _

theorem degree_le (hn : n≠0) (hq : quiet z n) (hz : 0<z) (ht : n<z^5) :
    degree n≤4 := by
  have h : z^degree n ≤ n := by
    rw [degree,←prod_const]
    refine le_trans (prod_le_prod' (fun p hp => (hq p hp).le)) ?_
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  by_contra! he
  exact ht.not_ge ((Nat.pow_le_pow_right hz he).trans h)

theorem slots_zero {k a : ℕ} (hk : 1≤k) (hu : k≤4) (ha : a≤k)
    (hl : k≤2 → a<k) :
    slots k a=0 ↔ (k=1 ∧ a=0) ∨ (k=2 ∧ a=1) ∨ (k=3 ∧ a=3) := by
  interval_cases k <;> norm_num [slots] at * <;> omega

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughBoth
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

theorem small_degree (hs : Squarefree n) (hb : 1≤B) (hn : B^2<n) (hk : degree n≤2) :
    count B n<degree n := by
  by_contra! h
  have he : level B n=n.primeFactors :=
    eq_of_subset_of_card_le (filter_subset _ _) h
  have hi : n ≤ B^(degree n) := by
    rw [degree,←prod_const]
    calc
      _ = ∏ p∈n.primeFactors,p := (Nat.prod_primeFactors_of_squarefree hs).symm
      _ ≤ _ := prod_le_prod' (fun p hp => (mem_filter.mp (show p∈level B n from he.symm ▸ hp)).2)
  exact hn.not_ge (hi.trans (Nat.pow_le_pow_right hb hk))

abbrev Code := ℕ × ℕ
def key (B n : ℕ) : Code := (degree n,count B n)
def keys : Finset Code := range 5 ×ˢ range 5

def frac (mode : Bool) (a b : Code) : ℂ :=
  score mode (a.2+b.2) / (slots (a.1+b.1) (a.2+b.2) : ℂ)
def side (B z d : ℕ) := B<d ∧ quiet z d ∧ key B d∈keys
def cutL (B z : ℕ) (a : Code) (d : ℕ) : ℂ :=
  if side B z d ∧ key B d=a then 1 else 0
def cutR (mode : Bool) (B z : ℕ) (a : Code) (m : ℕ) : ℂ :=
  if side B z m then frac mode a (key B m) else 0
def both (mode : Bool) (B z d m : ℕ) :=
  ∑ a∈keys,cutR mode B z a m * cutL B z a d
def total (mode : Bool) (B z n : ℕ) :=
  ∑ d∈n.divisors, both mode B z d (n/d)

theorem both_eq (mode : Bool) (B z d m : ℕ) :
    both mode B z d m = if side B z d ∧ side B z m then frac mode (key B d) (key B m)
      else 0 := by
  unfold both
  by_cases h : side B z d
  · rw [sum_eq_single_of_mem _ h.2.2]
    · simp [cutL,cutR,h]
    · intro b _ he
      simp [cutL,Ne.symm he]
  simp [cutL,h]

theorem key_mem (h : degree n≤4) (B : ℕ) : key B n∈keys :=
  mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),
    mem_range.mpr (Nat.lt_succ_of_le ((count_le B n).trans h))⟩

theorem both_valid (hk : degree n≤4) (hs : Squarefree n) (hd : d∈n.divisors)
    (B z : ℕ) (mode : Bool) :
    both mode B z d (n/d) =
      if quiet z n ∧ B<d ∧ B<n/d then score mode (count B n)/(slots (degree n) (count B n):ℂ)
      else 0 := by
  obtain ⟨hh,h₀⟩ := Nat.mem_divisors.mp hd
  have hx := Nat.mul_div_cancel' hh
  obtain ⟨h₁,h₂⟩ := degree_split (B:=B) (show Squarefree (d*(n/d)) by rwa [hx])
  rw [hx] at h₁ h₂
  obtain ⟨hd',hm'⟩ := mul_ne_zero_iff.mp (show d*(n/d)≠0 by rwa [hx])
  have hq := quiet_mul (z:=z) hd' hm'
  rw [hx] at hq
  rw [both_eq]
  simp only [side,key_mem (show degree d≤4 by omega),key_mem (show degree (n/d)≤4 by omega),
    hq,and_true]
  simp only [frac,key,h₁,h₂]
  split_ifs <;> first | rfl | tauto

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughDebt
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

def remains (mode : Bool) (B z n : ℕ) :=
  value B z (keep z mode) n-total mode B z n

def core (mode : Bool) (k a : ℕ) := if k=1 ∧ a=0 then (1:ℂ)
  else if k=2 ∧ a=1 then score mode 1
  else if k=3 ∧ a=3 then score mode 3 else 0

theorem rough_only (hq : ¬quiet z n) (hn : 1<n) (mode : Bool) (B : ℕ) :
    remains mode B z n=0 := by
  have he : total mode B z n=0 := by
    refine sum_eq_zero ?_
    intro d hd
    rw [both_eq,ite_eq_right]
    intro h
    have hx := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (show d*(n/d)≠0 by rw [hx];omega)
    exact hq (hx ▸ (quiet_mul h₁ h₂).mpr ⟨h.1.2.1,h.2.2.1⟩)
  simp [remains,he,value,(quiet_iff hn).not.mp hq]

theorem signed (hn : 1<n) (hq : quiet z n) (hb : 1≤B) (hz : B≤z^2)
    (ht : B^2<n) (hr : n<z^5) (hs : Squarefree n) (mode : Bool) :
    remains mode B z n=core mode (degree n) (count B n) := by
  have hk := degree_le hs.ne_zero hq (show 0<z by nlinarith) hr
  have h₀ : 1≤degree n := card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  have hl := slots_zero h₀ hk (count_le B n) (small_degree hs hb ht)
  have he : total mode B z n = (slots (degree n) (count B n):ℂ) *
      (score mode (count B n)/(slots (degree n) (count B n):ℂ)) := by
    rw [total,sum_congr rfl (fun d hd => both_valid hk hs hd B z mode)]
    simp only [hq,true_and,←sum_filter,sum_const,nsmul_eq_mul,←balance_size hn hq hb hz ht hs,middle]
  rw [remains,value_keep hn hb hz,ite_eq_left hq,he]
  by_cases h : slots (degree n) (count B n)=0
  · rw [h,Nat.cast_zero,zero_mul,sub_zero]
    rcases hl.mp h with h|h|h <;> simp [h.1,h.2,core,score]
  · have hh := hl.not.mp h
    push Not at hh
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h),sub_self]
    unfold core
    split_ifs <;> first | rfl | omega

theorem frac_norm {a b : Code} (ha : a∈keys) (hb : b∈keys) (mode : Bool) :
    ‖frac mode a b‖≤9 := by
  have hale := mem_range.mp (mem_product.mp ha).2
  have hble := mem_range.mp (mem_product.mp hb).2
  unfold frac
  by_cases h : slots (a.1+b.1) (a.2+b.2)=0
  · simp [h]
  rw [norm_div,Complex.norm_natCast]
  apply le_trans (div_le_self (norm_nonneg _) (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h)))
  unfold score
  apply (norm_add_le ..).trans
  rw [norm_one,norm_mul,Complex.norm_natCast]
  cases mode <;> simp <;> exact_mod_cast (show 1+(a.2+b.2)≤9 by omega)

theorem norm_total (mode : Bool) (B z n : ℕ) :
    ‖total mode B z n‖≤(n.divisors.card:ℝ)*9 := by
  rw [←nsmul_eq_mul]
  refine (norm_sum_le ..).trans (sum_le_card_nsmul _ _ _ ?_)
  intro d _
  rw [both_eq]
  split
  · rename_i h
    exact frac_norm h.1.2.2 h.2.2.2 mode
  · simp

theorem norm_remains (mode : Bool) (B z n : ℕ) :
    ‖remains mode B z n‖≤(n.divisors.card:ℝ)*10 := by
  have h : ‖value B z (keep z mode) n‖≤(n.divisors.card:ℝ)*1 := by
    unfold value
    split
    · rw [←nsmul_eq_mul]
      refine (norm_sum_le ..).trans (sum_le_card_nsmul _ _ _ ?_)
      intro d _
      unfold short
      split;exact keep_le ..;simp
    simp
  exact (norm_sub_le ..).trans ((add_le_add h (norm_total mode B z n)).trans_eq (by ring))

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RoughSplit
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

theorem use_total (l t B z : ℕ) (mode : Bool) (g : ℕ → ℂ) :
    weight l t (total mode B z) g =
      ∑ a∈keys,bilinear l t (cutR mode B z a) (cutL B z a) g := by
  have hu : ∀ p∈orient l t,p.1*p.2∈Ioc l t := fun _ hp => (mem_filter.mp hp).2
  have he : weight l t (total mode B z) g =
      ∑ a∈orient l t,both mode B z a.1 a.2*g (a.2*a.1) := by
    rw [←sum_fiberwise_of_maps_to (g:=fun a : ℕ × ℕ => a.1*a.2) hu]
    exact sum_congr rfl fun n hn => (divisors hn (both mode B z)).symm
  rw [he,orient,sum_filter,sum_product]
  simp only [bilinear,gate,mul_ite,mul_zero]
  rw [sum_comm (s:=keys)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s:=keys)]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_comm d m]
  by_cases h : m*d∈Ioc l t <;> simp [h,both,sum_mul]

theorem cutL_small (B z n : ℕ) (a : Code) : ‖cutL B z a n‖≤1 := by
  unfold cutL;split <;> simp

theorem cutR_small (B z n : ℕ) (a : Code) (ha : a∈keys) (mode : Bool) :
    ‖cutR mode B z a n‖≤9 := by
  unfold cutR
  split
  · rename_i h;exact frac_norm ha h.2.2 _
  · simp

variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u β γ : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t X B Z : ι → ℕ}

theorem in_range (hs : s.Ultra) (ht : Count s t 1) (hb : Count s B γ)
    (mode : Bool) (a : ι → Code) :
    Proper γ s l t (fun i => cutR mode (B i) (Z i) (a i))
      (fun i => cutL (B i) (Z i) (a i)) := by
  intro j b hj h
  refine ⟨?_,Or.inl (hs.order hb.rate ((hj.mul (s.c 2)).adjust (add_zero _)).rate ?_)⟩
  · have e : γ+b≤1 := by
      apply hs.order (hb.mul hj).rate ht.rate
      filter_upwards [h] with i hi
      obtain ⟨n,hn,hk,_,m,_,h₀,h₁⟩ := hi
      have he : B i< m := by
        unfold cutR at h₁
        split at h₁
        · exact (show side (B i) (Z i) m from ‹_›).1
        · contradiction
      exact Nat.cast_le.mpr ((Nat.mul_le_mul he.le (log_range hn hk).1).trans (mem_Ioc.mp h₀).2)
    linarith
  · filter_upwards [h] with i hi
    obtain ⟨n,hn,hk,h₁,_⟩ := hi
    have he : B i<n := by
      unfold cutL at h₁
      split at h₁
      · rename_i h;exact h.1.1
      · contradiction
    exact Nat.cast_le.mpr (he.le.trans (log_range hn hk).2.1.le)

theorem total_power (hs : s.Ultra) (ht : Window s X l t)
    (hc : Live s c false d u) (hg : Strong s c false d γ) (hγ : 1/3≤γ) (hhγ : γ<1/2)
    (hB : Count s B γ) (mode : Bool) (Z : ι → ℕ) :
    Power s c fun i => weight (l i) (t i) (total mode (B i) (Z i)) := by
  let q := fun i a P => (c i).Has P
    (bilinear (l i) (t i) (cutR mode (B i) (Z i) a) (cutL (B i) (Z i) a))
  have hkp : keys.Nonempty := ⟨(0,0),by simp [keys]⟩
  have hh : ∀ᶠ _i in s.l,keys.Nonempty := Eventually.of_forall fun _ => hkp
  have he : ∀ a : ι → Code,(∀ᶠ i in s.l,a i∈keys) →
      Economy s fun i => q i (a i) := by
    intro a ha
    refine full hs ht hc hg hγ hhγ (unit_cost fun _ _ => cutL_small ..)
      ⟨_,s.fixed (by norm_num : (0:ℝ)<9),?_⟩ (in_range hs ht.ends.2 hB mode a)
    exact ha.mono fun i hi n _ => cutR_small _ _ _ _ hi _
  obtain ⟨b,C,hb,hC,hf⟩ := Economy.every (q:=q) hh (fun _ _ _ _ h hv => has_mono hv h) he
  refine ⟨_,_,hb,hC.smul (Nat.cast_pos.mpr (card_pos.mpr hkp)),?_⟩
  filter_upwards [hf] with i hi F e h₁ h₂
  rw [use_total,←nsmul_eq_mul]
  exact (norm_sum_le ..).trans (sum_le_card_nsmul _ _ _ (fun a ha => hi a ha F e h₁ h₂))

end Rough
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end
