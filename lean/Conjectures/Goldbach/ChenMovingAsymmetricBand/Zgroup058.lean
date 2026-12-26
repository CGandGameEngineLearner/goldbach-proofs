import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup057

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutApprox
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
open Mellin Real
variable {c : Chart} {d : Rect.Domain} {m n j k W Y l t : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z g : ℕ → ℂ} {L B R : ℝ} {σ : Bool}

def gate (l t : ℕ) (f : ℕ → ℂ) (n : ℕ) := if n∈Ioc l t then f n else 0

def select (l t y : ℕ) (w : ℕ → ℂ) (n : ℕ) := if y*n∈Ioc l t then w n else 0

def bands (d : Rect.Domain) (W : ℕ) := range (d.M/W+1)

def approx (d : Rect.Domain) (l t W : ℕ) (z w g : ℕ → ℂ) :=
  ∑ k∈bands d W,field (segment d (k*W) ((k+1)*W)) z (select l t (k*W) w) g

def rounded (W m : ℕ) := (m-1)/W*W

theorem r_mem (h : 0<W) (hm : 0< m) (k : ℕ) :
    m∈Ioc (k*W) ((k+1)*W) ↔ (m-1)/W=k := by
  rw [mem_Ioc,le_antisymm_iff,←Nat.lt_succ_iff (n:=k) (m:=(m-1)/W),Nat.div_lt_iff_lt_mul h,
    Nat.le_div_iff_mul_le h,Nat.succ_eq_add_one]
  omega

theorem r_width (h : 0<W) (hm : 0< m) : rounded W m≤ m ∧ m≤rounded W m+W := by
  have hx := mem_Ioc.mp ((r_mem h hm _).mpr rfl)
  rw [Nat.succ_mul] at hx
  exact ⟨hx.1.le,hx.2⟩

theorem approx_eq (hd : d.H≤d.M) (h : 0<W) (l t : ℕ) (z w g : ℕ → ℂ) :
    approx d l t W z w g =
      ∑ m∈d.rows, ∑ n∈d.cols,z m*select l t (rounded W m) w n*g (m*n) := by
  unfold approx
  simp_rw [field_segment hd]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hm₁ := (mem_Ioc.mp hm).1
  have hm₂ := (mem_Ioc.mp hm).2
  have hr : (m-1)/W∈bands d W :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((Nat.sub_le m _).trans hm₂)))
  rw [sum_eq_single_of_mem _ hr]
  · rw [ite_eq_left ((r_mem h (Nat.zero_lt_of_lt hm₁) _).mpr rfl)];rfl
  intro j hj hn
  exact ite_eq_right (mt (r_mem h (Nat.zero_lt_of_lt hm₁) j).mp (Ne.symm hn))

def rim (l t E : ℕ) := Ioc l (l+E) ∪ Ioc t (t+E)

theorem rim_size (l t E : ℕ) : (rim l t E).card≤2*E := by
  apply (card_union_le ..).trans
  simp [Nat.card_Ioc,two_mul]

def diff (l t W : ℕ) (z w g : ℕ → ℂ) (m n : ℕ) :=
  z m*w n*gate l t g (m*n)-z m*select l t (rounded W m) w n*g (m*n)

theorem diff_size (h : 0<W) (hm : 0< m) (hn : n≤Y) (l t : ℕ) (z w g : ℕ → ℂ) :
    ‖diff l t W z w g m n‖ ≤
      if m*n∈rim l t (W*Y) then ‖z m‖*‖w n‖*‖g (m*n)‖ else 0 := by
  obtain ⟨hl,hu⟩ := r_width h hm
  have hx := Nat.mul_le_mul_right n hl
  have hy := Nat.mul_le_mul_right n hu
  rw [add_mul] at hy
  have hw := Nat.mul_le_mul_left W hn
  simp only [diff,gate,select,rim,mem_union,mem_Ioc]
  split_ifs <;> first | solve | omega | simp [norm_mul] <;> positivity
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutEdge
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
open Mellin Real
variable {c : Chart} {d : Rect.Domain} {m n j k W Y l t : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z g : ℕ → ℂ} {L B R : ℝ} {σ : Bool}

def values (d : Rect.Domain) :=
  (d.rows ×ˢ d.cols).image fun p => p.1*p.2

def edge (d : Rect.Domain) (l t W : ℕ) := (values d) ∩ rim l t (W*d.U)

theorem values_pos (h : Rect.Fit d false L) (hm : m∈values d) :
    L≤(m:ℝ) ∧ m≤d.M*d.U ∧ Real.log (m/L)<2*π := by
  obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp hm
  obtain ⟨hi,hj⟩ := mem_product.mp hi
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
  obtain ⟨hc,hd⟩ := mem_Icc.mp hj
  have hx : L≤((i*j:ℕ):ℝ) := h.low.trans (Nat.cast_le.mpr (Nat.mul_le_mul
      ((Nat.div_le_self _ _).trans ha.le) hc))
  have hu := Nat.mul_le_mul hb hd
  exact ⟨hx,hu,(log_le_log (div_pos (h.base.trans_le hx) h.base)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) h.base.le)).trans_lt h.log_bound⟩

theorem edge_pos (h : Rect.Fit d false L) (l t W : ℕ) :
    Positioned (edge d l t W) L (d.M*d.U) := fun _ hm => values_pos h (mem_inter.mp hm).1

theorem edge_size (d : Rect.Domain) (l t W : ℕ) : (edge d l t W).card≤2*(W*d.U) :=
  (card_le_card inter_subset_right).trans (rim_size ..)

theorem hits (hd : Rect.Fit d false L) (hn : n∈values d) :
    ((d.rows ×ˢ d.cols).filter (fun p => p.1*p.2=n)).card ≤ tau (d.M*d.U) := by
  have h := values_pos hd hn
  have hp : n≠0 := by intro he;rw [he,Nat.cast_zero] at h;exact hd.base.not_ge h.1
  apply le_trans _ (tau_bound _ _ h.2.1)
  apply card_le_card_of_injOn Prod.fst
  · exact fun x hx => Nat.mem_divisors.mpr ⟨⟨x.2,(mem_filter.mp hx).2.symm⟩,hp⟩
  intro x hx y hy he
  have hk := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [he] at hk
  exact Prod.ext he (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt
    (mem_Ioc.mp (mem_product.mp (mem_filter.mp hy).1).1).1) hk)

theorem cap (hc : c.Sound) (hs : c.σ=false) (hn : n≤Y) :
    ‖c.coeff n‖ ≤ (tau (Y+2):ℝ)*2 := by
  have hsub : (c.V.filter (fun j => (n:ZMod (rowAt c.p c.σ c.w j).q)=(rowAt c.p c.σ c.w j).a))
      ⊆ (n+2).divisors := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    have hx := (hit _ _ (hc.ok _ hj) _).mp he
    have ha := (side_iff (σ:=c.σ) (n:=n) (j:=j) (by simp [hs])).mp hx.2
    exact Nat.mem_divisors.mpr ⟨by simpa [Rect.side,hs] using ha,by omega⟩
  rw [coeff,Prime.seen,←sum_filter]
  refine le_trans (norm_sum_le ..) ((sum_le_card_nsmul _ _ (2:ℝ) ?_).trans ?_)
  · intro j hj
    have hh := (mem_filter.mp hj).1
    rw [value _ _ (hc.ok j hh)]
    exact hc.wt _ hh
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hsub).trans
    (tau_bound _ _ (Nat.add_le_add_right hn 2)))) (by norm_num)
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutError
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
open Mellin Real
variable {c : Chart} {d : Rect.Domain} {m n j k W Y l t : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z g : ℕ → ℂ} {L B R : ℝ} {σ : Bool}

def rawError (d : Rect.Domain) (l t W : ℕ) (z w g : ℕ → ℂ) :=
    field d z w (gate l t g)-approx d l t W z w g

def damage (d : Rect.Domain) (L R : ℝ) :=
  (tau (d.M*d.U):ℝ)*(L*R*(tau (d.M*d.U+2)*2))

theorem aggregate (hd : Rect.Fit d false c.Y) (hc : c.Sound) (hs : c.σ=false) (h : 0<W)
    (hL : 0≤L) (hR : 0≤R) (hz : ∀ m∈d.rows,‖z m‖≤L) (hw : ∀ n∈d.cols,‖w n‖≤R)
    (l t : ℕ) (F : Finset ℤ) (a : ℤ → ℂ) :
    ‖rawError d l t W z w (c.term F a)‖ ≤
      damage d L R * ∑ n∈edge d l t W,‖Mellin.test F a c.Y n‖ := by
  let g := c.term F a
  have hu : ∀ p∈d.rows ×ˢ d.cols,p.1*p.2∈values d := fun _ hp => mem_image_of_mem _ hp
  have hh : rawError d l t W z w g =
      ∑ p∈d.rows ×ˢ d.cols,diff l t W z w g p.1 p.2 := by
    rw [rawError,approx_eq hd.range h,sum_product]
    simp only [field,diff,sum_sub_distrib]
  change ‖rawError _ _ _ _ _ _ g‖≤_
  rw [hh,←sum_fiberwise_of_maps_to (g:=fun p : ℕ × ℕ => p.1*p.2) hu]
  refine le_trans (norm_sum_le ..) ?_
  have he : edge d l t W=(values d).filter fun m => m∈rim l t (W*d.U) := by
    ext; simp [edge]
  rw [he,mul_sum,sum_filter]
  apply sum_le_sum
  intro x hx
  have ht := hits hd hx
  apply le_trans (norm_sum_le ..)
  split_ifs with hx'
  · let B := L*R*(tau (d.M*d.U+2)*2)*‖Mellin.test F a c.Y x‖
    apply (sum_le_card_nsmul _ _ B ?_).trans
    · have hb : 0≤B := by unfold B; positivity
      rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hb).trans_eq (by unfold damage B;ring)
    intro p hp
    obtain ⟨hp,hv⟩ := mem_filter.mp hp
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    refine le_trans (diff_size h (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) (mem_Icc.mp hn).2 _ _ _ _ _) ?_
    rw [hv,ite_eq_left hx']
    have hc := cap hc hs (values_pos hd hx).2.1
    unfold B g term
    rw [norm_mul,mul_assoc (L*R)]
    exact mul_le_mul (mul_le_mul (hz _ hm) (hw _ hn) (norm_nonneg _) hL)
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
      (by positivity) (by positivity)
  · apply sum_nonpos
    intro p hp
    obtain ⟨hp,hv⟩ := mem_filter.mp hp
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    refine le_trans (diff_size h (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) (mem_Icc.mp hn).2 _ _ _ _ _) ?_
    rw [hv,ite_eq_right hx']
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutSample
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
open Mellin Real
variable {c : Chart} {d : Rect.Domain} {m n j k W Y l t : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z g : ℕ → ℂ} {L B R : ℝ} {σ : Bool}
open Kernel

theorem ample (hd : Rect.Fit d false c.Y) (hn : 0<c.N) (hh : c.N≤d.M*d.U)
    (hb : band F (Rect.mesh c.N)) (ha : Budget F 4 c.P a) (l t W : ℕ) :
    (∑ n∈edge d l t W,‖Mellin.test F a c.Y n‖)^2 ≤
      2*((W*d.U:ℕ):ℝ)*(3*finer (d.M*d.U)*4) := by
  have hp := hn.trans_le hh
  obtain ⟨he,hp',hu⟩ := fine hp
  have h₁ : ((d.M*d.U:ℕ):ℝ)*delta (d.M*d.U)<1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    rw [←mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
    linarith [(Nat.cast_pos.mpr hp : (0:ℝ)<↑(d.M*d.U))]
  have h₂ : band F (delta (d.M*d.U)) := by
    have h₃ : delta (d.M*d.U)≤Rect.mesh c.N :=
      hu.trans (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num)))
    exact fun m hm => (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)).trans (hb m hm)
  have ht := (edge_pos hd l t W).cost hd.base hp' he h₁ h₂ a
  apply (sq_sum_le_card_mul_sum_sq ..).trans
  exact mul_le_mul (by exact_mod_cast edge_size d l t W)
    (ht.trans (mul_le_mul_of_nonneg_left ha.l2 (by positivity)))
    (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)

def price (d : Rect.Domain) (W : ℕ) (L R : ℝ) :=
  damage d L R ^ 2 * (2*((W*d.U:ℕ):ℝ)*(3*finer (d.M*d.U)*4))

theorem raw_bound (hd : Rect.Fit d false c.Y) (hc : c.Sound) (hs : c.σ=false) (h : 0<W)
    (hL : 0≤L) (hR : 0≤R) (hz : ∀ m∈d.rows,‖z m‖≤L) (hw : ∀ n∈d.cols,‖w n‖≤R)
    (hn : 0<c.N) (hh : c.N≤d.M*d.U) (hB : 0≤B)
    (hp : price d W L R ≤ B^2) (l t : ℕ) :
    c.Has B (rawError d l t W z w) := by
  intro F a hb ha
  apply (aggregate hd hc hs h hL hR hz hw _ _ _ _).trans
  apply le_of_sq_le_sq _ hB
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (ample hd hn hh hb ha l t W) (sq_nonneg _)).trans hp

open Mellin Real
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t : ι → ℕ}
variable {L R : ι → ℝ} {e : ℝ}

theorem cost_rate (h : Shape s D false b) (hw : Count s W (1-b-e))
    (hl : Rate s L 0) (hr : Rate s R 0) :
    Rate s (fun i => price (D i) (W i) (L i) (R i)) (2-e) := by
  have h₀ := (h.right.mul h.hi).adjust (show 1-b+b=1 by ring)
  have hz := (h₀.add (s.c 2)).tau_rate.rate
  have h₂ := s.fixed (show (0:ℝ)<2 by norm_num)
  have hf := (h₀.rate.smul (show (0:ℝ)<4*π by positivity)).integer zero_le_one
  have hg := h₀.tau_rate.rate.mul ((hl.mul hr).mul (hz.mul h₂))
  have hv := ((hw.mul h.hi).rate.smul (show (0:ℝ)<2 by norm_num)).mul
    ((hf.rate.smul (show (0:ℝ)<3 by norm_num)).mul (s.fixed (show (0:ℝ)<4 by norm_num)))
  exact ((hg.pow 2).mul hv).adjust (by norm_num;ring)
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutUniform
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
open Mellin Real
variable {c : Chart} {d : Rect.Domain} {m n j k W Y l t : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z g : ℕ → ℂ} {L B R : ℝ} {σ : Bool}
def choice (d : Rect.Domain) := (range (d.M+1)) ×ˢ (range (d.M+1))

def chunk (d : Rect.Domain) (l t : ℕ) (z w : ℕ → ℂ) (p : ℕ × ℕ) :=
  field (segment d p.1 p.2) z (select l t p.1 w)

theorem approx_has (h : ∀ p∈choice d,c.Has B (chunk d l t z w p)) (hw : 0<W) :
    c.Has ((bands d W).card*B) (approx d l t W z w) := by
  intro F a hf ha
  apply (norm_sum_le ..).trans
  rw [←nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro k hk
  have hl := (Nat.le_div_iff_mul_le hw).mp (Nat.le_of_lt_succ (mem_range.mp hk))
  let p := (k*W,min d.M ((k+1)*W))
  have hp : p∈choice d := mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),
    mem_range.mpr (Nat.lt_succ_of_le (min_le_left ..))⟩
  have hh := h p hp F a hf ha
  simpa only [chunk,p,segment,min_self,←min_assoc] using hh

open Mellin Real
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t : ι → ℕ}

theorem uniform (h : Strip s c D z) (hw : Cheap s w) (l t : ι → ℕ) :
    Economy s (fun i B => ∀ p∈choice (D i),(c i).Has B
      (chunk (D i) (l i) (t i) (z i) (w i) p)) := by
  refine Economy.every (q:=fun i p B => (c i).Has B
    (chunk (D i) (l i) (t i) (z i) (w i) p))
      (Eventually.of_forall fun i => ⟨(0,0),by simp [choice]⟩)
      (fun _ _ _ _ h hk => has_mono hk h) ?_
  intro p hp
  refine h (fun i => (p i).1) (fun i => (p i).2)
    (fun i => select (l i) (t i) (p i).1 (w i)) ?_
  obtain ⟨R,hr,hw⟩ := hw
  refine ⟨_,hr,?_⟩
  filter_upwards [hr.pos,hw] with i hr hw n
  unfold select
  split
  · exact hw n
  · simpa using hr.le

def RowCost (s : Scale ι) (D : ι → Rect.Domain) (z : ι → ℕ → ℂ) :=
  ∃ L : ι → ℝ, Rate s L 0 ∧ ∀ᶠ i in s.l,∀ m∈(D i).rows,‖z i m‖≤L i

theorem clip (hd : Shape s D false b) (hc : Live s c false d u)
    (h : Strip s c D z) (hb : b<1) (hz : RowCost s D z) (hw : Cheap s w) (l t : ι → ℕ) :
    Power s c fun i => fun g => field (D i) (z i) (w i) (gate (l i) (t i) g) := by
  obtain ⟨v,B,hv,hB,ht⟩ := uniform h hw l t
  obtain ⟨L,hL,hz⟩ := hz
  obtain ⟨R,hR,hw⟩ := hw
  obtain ⟨e,he,he'⟩ := exists_between (lt_min (sub_pos.mpr hb) (sub_pos.mpr hv))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he'
  let W := fun i => ⌈s.X i^(1-b-e)+1⌉₊
  have hW : Count s W (1-b-e) := (s.rpower _).integer (by linarith)
  have hK : Count s (fun i => (bands (D i) (W i)).card) e := by
    simp only [bands,card_range]
    exact ((hd.right.div hW (by linarith)).add (s.c 1)).adjust
      (by rw [max_eq_left (by linarith)];ring)
  let E := fun i => s.X i^(1-e/4)
  have hE : Rate s E (1-e/4) := s.rpower _
  have hpr := (cost_rate hd hW hL hR).lt (hE.pow 2) (by norm_num;linarith)
  have hn := hc.freq.le (hd.right.mul hd.hi) (by linarith)
  refine ⟨_,_,max_lt (by linarith) (by linarith),hE.add (hK.rate.mul hB),?_⟩
  filter_upwards [ht,hz,hw,hpr,hn,hc.freq.pos,hW.pos,hL.pos,hR.pos,hE.pos,
    hd.fit,hc.sound] with i ht hz hw hpr hn hf hw' hl hr he hd hs F a hb ha
  dsimp only
  rw [←sub_add_cancel (field _ _ _ _) (approx (D i) (l i) (t i) (W i) (z i) (w i)
    ((c i).term F a))]
  apply (norm_add_le ..).trans
  exact add_le_add
    (raw_bound (d:=D i) (c:=c i) (by rw [hc.eq];exact hd) hs (hc.sign i) hw' hl.le hr.le hz
      (fun n _ => hw n) hf hn he.le hpr.le _ _ F a hb ha)
    (approx_has ht hw' F a hb ha)
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutWindow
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
open Mellin Real
variable {c : Chart} {d : Rect.Domain} {m n j k W Y l t : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z g : ℕ → ℂ} {L B R : ℝ} {σ : Bool}

def deck (l t k : ℕ) : Rect.Domain := ⟨l/(k*2),t/k,k,k*2⟩

theorem deck_width {X : ℕ} (ht : Band X l t) (hx : 0<X) (hk : 0<k) (hl : 8*k≤l) :
    Wide (deck l t k) (loc X) := by
  obtain ⟨_,h₁,_,h₂,h₃⟩ := ht
  unfold cut at h₂
  have hp : 0<loc X := by unfold loc; positivity
  have ha : l/(k*2)≤t/k := by
    rw [Nat.le_div_iff_mul_le hk]
    exact (Nat.mul_le_mul_left (l/(k*2)) (show k≤k*2 by omega)).trans
      ((Nat.div_mul_le_self ..).trans h₁)
  have hb : X≤16*(l/(k*2)/2*k) := by
    have hg := Nat.mod_add_div l (k*2*2)
    have hi := Nat.mod_lt l (show 0<k*2*2 by positivity)
    rw [Nat.div_div_eq_div_mul]
    rw [show k*2*2*(l/(k*2*2))=4*(l/(k*2*2)*k) by ring] at hg
    omega
  have hc : loc X≤((l/(k*2)/2*k:ℕ):ℝ) := by
    unfold loc
    have hj : (X:ℝ)≤16*↑(l/(k*2)/2*k) := by exact_mod_cast hb
    linarith only [hj,Nat.cast_nonneg (α:=ℝ) (l/(k*2)/2*k)]
  have hd : 2*(t/k*(k*2))≤8*X := by
    rw [show 2*(t/k*(k*2))=4*(t/k*k) by ring]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self t k)).trans (by omega)
  have hu : 0<t/k := Nat.div_pos (by omega) hk
  refine ⟨⟨hp,hk,fun he => by contradiction,hc,?_,ha⟩,by simp [deck];omega,?_⟩
  · simp only [deck]
    apply (log_lt_iff_lt_exp (by positivity)).mpr
    apply lt_of_le_of_lt _ (exp_lt_exp.mpr (show (6:ℝ)<2*π by linarith [pi_gt_three]))
    have he : (192:ℝ)≤exp 6 := by
      rw [show (6:ℝ)=↑(6:ℕ)*1 by norm_num,exp_nat_mul]
      exact le_trans (by norm_num : (192:ℝ)≤(27/10:ℝ)^6)
        (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
    apply le_trans _ he
    rw [div_le_iff₀ hp]
    unfold loc
    exact le_trans (Nat.cast_le.mpr hd) (by push_cast; linarith)
  · have hm : X≤8*(l/(k*2)*k) := by
      rw [show 16*(l/(k*2)/2*k)=8*((l/(k*2)/2*2)*k) by ring] at hb
      exact hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)))
    have hm' : (X:ℝ)≤8*↑(l/(k*2)*k) := by exact_mod_cast hm
    simp only [deck,loc]
    linarith

open Mellin Real
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t : ι → ℕ}
variable {X : ι → ℕ}

structure Window (s : Scale ι) (X l t : ι → ℕ) : Prop where
  base : ∀ i,s.X i=loc (X i)
  band : ∀ᶠ i in s.l,Band (X i) (l i) (t i)

theorem Window.size (h : Window s X l t) : Count s X 1 :=
  (s.rate.smul (show (0:ℝ)<24 by norm_num)).congr (Eventually.of_forall fun i =>
    by simp only [h.base,loc];ring)

theorem Window.ends (h : Window s X l t) : Count s l 1 ∧ Count s t 1 := by
  have hl := h.size.rate.smul (show (0:ℝ)<1/2 by norm_num)
  have hu := h.size.rate.smul (show (0:ℝ)<2 by norm_num)
  constructor <;> apply hl.squeeze hu
  all_goals
    filter_upwards [h.band] with i hi
    obtain ⟨_,hb,_,hc,hd⟩ := hi
    unfold cut at hc
    have hx : (X i:ℝ) ≤ 2*l i := by exact_mod_cast (show X i≤2*l i by omega)
    have hy : (t i:ℝ) ≤ 2*X i := by exact_mod_cast hd
    linarith [(Nat.cast_le.mpr hb : (l i:ℝ)≤t i)]

theorem Window.build (h : Window s X l t) (hk : Count s k b) (he : b<1) :
    Shape s (fun i => deck (l i) (t i) (k i)) false b ∧
    ∀ᶠ i in s.l,Wide (deck (l i) (t i) (k i)) (s.X i) := by
  have hf : ∀ᶠ i in s.l,Wide (deck (l i) (t i) (k i)) (s.X i) := by
    filter_upwards [h.band,h.size.pos,hk.pos,((s.c 8).mul hk).le h.ends.1 (by linarith)]
      with i hi hx hk ht
    rw [h.base]
    exact deck_width hi hx hk ht
  have hu := (hk.mul (s.c 2)).adjust (add_zero _)
  exact ⟨⟨((h.ends.1.div hu he).div (s.c 2) (by linarith)).adjust (sub_zero _),
    h.ends.2.div hk he,hk,hu,hf.mono fun _ hi => hi.toFit⟩,hf⟩
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutSlices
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
open Mellin Real
variable {c : Chart} {d : Rect.Domain} {m n j k W Y l t : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z g : ℕ → ℂ} {L B R : ℝ} {σ : Bool}

def pin (t j : ℕ) (w : ℕ → ℂ) (n : ℕ) :=
  if n∈Icc 1 t ∧ Nat.log 2 n=j then w n else 0

def bilinear (l t : ℕ) (z w g : ℕ → ℂ) :=
  ∑ n∈Icc 1 t,∑ m∈Icc 1 t,z m*w n*gate l t g (m*n)

def slice (l t j : ℕ) (z w g : ℕ → ℂ) :=
  field (deck l t (2^j)) z (pin t j w) (gate l t g)

theorem log_range (hn : n∈Icc 1 t) (hj : Nat.log 2 n=j) :
    2^j≤n ∧ n<2^j*2 ∧ j∈bins t := by
  subst j
  exact ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt (mem_Icc.mp hn).1),
    by simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) n,
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hn).2))⟩

theorem deck_rows (hn : n∈Icc 1 t) (hj : Nat.log 2 n=j)
    (l : ℕ) (z w g : ℕ → ℂ) :
    (∑ m∈Icc 1 t,z m*w n*gate l t g (m*n)) =
    ∑ m∈(deck l t (2^j)).rows,z m*w n*gate l t g (m*n) := by
  symm
  apply sum_subset
  · intro m hm
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
    exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt h₁,h₂.trans (Nat.div_le_self ..)⟩
  intro m hm he
  have hk := log_range hn hj
  have hf : m*n∉Ioc l t := by
    intro hx
    obtain ⟨hl,ht⟩ := mem_Ioc.mp hx
    apply he
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul (by positivity :
        0<2^j*2)).mpr (hl.trans_le (Nat.mul_le_mul_left _ hk.2.1.le)),
      (Nat.le_div_iff_mul_le (by positivity : 0<2^j)).mpr
        ((Nat.mul_le_mul_left _ hk.1).trans ht)⟩
  simp [gate,hf]

theorem slice_eq (l t j : ℕ) (z w g : ℕ → ℂ) :
    slice l t j z w g =
      ∑ n∈(Icc 1 t).filter (fun n => Nat.log 2 n=j),
        ∑ m∈Icc 1 t,z m*w n*gate l t g (m*n) := by
  unfold slice field
  rw [sum_comm]
  have h : ((deck l t (2^j)).cols.filter fun n => n∈Icc 1 t ∧ Nat.log 2 n=j) =
      (Icc 1 t).filter (fun n => Nat.log 2 n=j) := by
    ext n
    rw [mem_filter,mem_filter]
    exact ⟨And.right,fun hn => ⟨mem_Icc.mpr
      ⟨(log_range hn.1 hn.2).1,(log_range hn.1 hn.2).2.1.le⟩,hn⟩⟩
  simp only [pin,mul_ite,ite_mul,mul_zero,zero_mul,←ite_sum_zero,←sum_filter]
  rw [h]
  apply sum_congr rfl
  intro n hn
  exact (deck_rows (mem_filter.mp hn).1 (mem_filter.mp hn).2 _ _ _ _).symm

theorem bilinear_eq (l t : ℕ) (z w g : ℕ → ℂ) :
    bilinear l t z w g = ∑ j∈bins t,slice l t j z w g := by
  simp_rw [slice_eq]
  exact (sum_fiberwise_of_maps_to (g:=Nat.log 2) (s:=Icc 1 t) (t:=bins t)
    (fun _ hn => (log_range hn rfl).2.2) _).symm
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutGroup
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
open Mellin Real
variable {c : Chart} {d : Rect.Domain} {m n j k W Y l t : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z g : ℕ → ℂ} {L B R : ℝ} {σ : Bool}

def active (l t j : ℕ) (z w : ℕ → ℂ) :=
  ∃ n∈Icc 1 t,Nat.log 2 n=j ∧ w n≠0 ∧ ∃ m∈Icc 1 t,m*n∈Ioc l t ∧ z m≠0

theorem inactive (h : ¬active l t j z w) (g : ℕ → ℂ) : slice l t j z w g=0 := by
  rw [slice_eq]
  apply sum_eq_zero
  intro n hn
  obtain ⟨hn,hj⟩ := mem_filter.mp hn
  apply sum_eq_zero
  intro m hm
  by_cases hw : w n=0
  · simp [hw]
  by_cases he : m*n∈Ioc l t
  · have hz : z m=0 := by by_contra hz;exact h ⟨n,hn,hj,hw,m,hm,he,hz⟩
    simp [hz]
  simp [gate,he]

theorem crop (l t j : ℕ) (z w g : ℕ → ℂ) :
    slice l t j (mask z 0 t) w g=slice l t j z w g := by
  rw [slice_eq,slice_eq]
  refine sum_congr rfl fun n hn => sum_congr rfl fun m hm => ?_
  have he : m∈Ioc 0 t := mem_Ioc.mpr (mem_Icc.mp hm)
  simp [mask,he]

open Mellin Real
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t : ι → ℕ}
variable {X : ι → ℕ}

def SizeOn (s : Scale ι) (t : ι → ℕ) (z : ι → ℕ → ℂ) :=
  ∃ B : ι → ℝ, Rate s B 0 ∧ ∀ᶠ i in s.l,∀ m∈Icc 1 (t i),‖z i m‖≤B i

theorem SizeOn.pin (h : SizeOn s t w) (j : ι → ℕ) :
    Cheap s fun i => Cut.pin (t i) (j i) (w i) := by
  obtain ⟨B,hB,ht⟩ := h
  refine ⟨_,hB,?_⟩
  filter_upwards [ht,hB.pos] with i ht hB n
  unfold Cut.pin
  split
  · rename_i he;exact ht _ he.1
  · simpa using hB.le

theorem SizeOn.mask (h : SizeOn s t z) : Cheap s (fun i => Cut.mask (z i) 0 (t i)) := by
  obtain ⟨B,hB,ht⟩ := h
  refine ⟨_,hB,?_⟩
  filter_upwards [ht,hB.pos] with i ht hB n
  unfold Cut.mask
  split
  · exact ht _ (mem_Icc.mpr (mem_Ioc.mp ‹_›))
  · simpa using hB.le

theorem SizeOn.rows (h : SizeOn s t z) (l k : ι → ℕ) :
    RowCost s (fun i => deck (l i) (t i) (k i)) z := by
  obtain ⟨B,hB,ht⟩ := h
  refine ⟨_,hB,?_⟩
  filter_upwards [ht] with i ht m hm
  exact ht m (mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hm).1,
    (mem_Ioc.mp hm).2.trans (Nat.div_le_self ..)⟩)

def SplitOK (s : Scale ι) (l t : ι → ℕ) (z w : ι → ℕ → ℂ) :=
  ∀ (j : ι → ℕ) (b : ℝ), Count s (fun i => 2^(j i)) b →
    (∀ᶠ i in s.l,active (l i) (t i) (j i) (z i) (w i)) →
      b≤2/3 ∧ (1/3≤b ∨ z=(fun _ _ => 1) ∨ z=(fun _ => logrow))

theorem local_slice (hs : s.Ultra) (ht : Window s X l t)
    (hc : Live s c false d u) (hg : Gap s c false d) (hw : SizeOn s t w)
    (hz : SizeOn s t z) (hp : SplitOK s l t z w)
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
    rcases lt_or_ge b (1/3) with ht|ht
    · rcases ha.resolve_left ht.not_ge with rfl|rfl
      · exact clip hd hc (strip_one hd hc hb (by linarith)) (by linarith) (hz.rows _ _)
          (hw.pin j) l t
      exact clip hd hc (strip_log hd hc hb (by linarith)) (by linarith) (hz.rows _ _)
        (hw.pin j) l t
    have h₀ := hz.mask
    obtain ⟨B,hB,ht'⟩ := h₀
    have hu := strip_double hd hh hc hg ht he hz.mask
    apply Packet.exchange (clip hd hc hu (by linarith) ⟨B,hB,
      ht'.mono fun _ hi m _ => hi m⟩ (hw.pin j) l t)
    exact Eventually.of_forall fun _ => crop _ _ _ _ _
  refine ⟨0,_,zero_lt_one,s.fixed zero_lt_one,?_⟩
  filter_upwards [ha] with i hi F a hb ha
  rw [inactive hi];simp
theorem whole (hs : s.Ultra) (ht : Window s X l t)
    (hc : Live s c false d u) (hg : Gap s c false d) (hw : SizeOn s t w)
    (hz : SizeOn s t z) (hp : SplitOK s l t z w) :
    Power s c fun i => bilinear (l i) (t i) (z i) (w i) := by
  let q := fun i j B => (c i).Has B (slice (l i) (t i) j (z i) (w i))
  have hh : Count s (fun i => (bins (t i)).card) 0 := by
    simp only [bins,card_range]
    exact ht.ends.2.log2 1
  have hn := hh.pos.mono fun i h => card_pos.mp h
  obtain ⟨b,B,hb,hB,hh'⟩ := Economy.every (q:=q) hn (fun _ _ _ _ h hv => has_mono hv h)
    (fun j hj => local_slice hs ht hc hg hw hz hp hj)
  refine ⟨_,_,by simpa using hb,hh.rate.mul hB,?_⟩
  filter_upwards [hh'] with i hi F a hf ha
  rw [bilinear_eq,←nsmul_eq_mul]
  exact (norm_sum_le ..).trans (sum_le_card_nsmul _ _ _ (fun j hj => hi _ hj F a hf ha))

end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutConvolve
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
open Mellin OAI.LargePrimeGaps
variable {m n l t T : ℕ} {f g : ArithmeticFunction ℝ} {w : ℕ → ℂ}
def orient (l t : ℕ) :=
  (Icc 1 t ×ˢ Icc 1 t).filter fun p => p.1*p.2∈Ioc l t

theorem orientation (hn : n∈Ioc l t) :
    (orient l t).filter (fun p => p.1*p.2=n)=n.divisorsAntidiagonal := by
  ext ⟨i,j⟩
  simp only [orient,mem_filter,mem_product,mem_Icc,Nat.mem_divisorsAntidiagonal]
  have he := mem_Ioc.mp hn
  constructor
  · intro h;exact ⟨h.2,by omega⟩
  rintro ⟨rfl,hp⟩
  obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hp
  have h₁ := Nat.pos_of_ne_zero hi
  have h₂ := Nat.pos_of_ne_zero hj
  exact ⟨⟨⟨⟨h₁,(Nat.le_mul_of_pos_right _ h₂).trans he.2⟩,
    ⟨h₂,(Nat.le_mul_of_pos_left _ h₁).trans he.2⟩⟩,hn⟩,rfl⟩

def lift (f : ArithmeticFunction ℝ) (n : ℕ) := (f n:ℂ)
def weigh (l t : ℕ) (f : ArithmeticFunction ℝ) (w : ℕ → ℂ) :=
  ∑ x∈Ioc l t,w x*lift f x

theorem convolution (l t : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    weigh l t (f*g) w = bilinear l t (lift g) (lift f) w := by
  have h : ∀ p∈orient l t,p.1*p.2∈Ioc l t := fun _ hp => (mem_filter.mp hp).2
  have hh : bilinear l t (lift g) (lift f) w =
      ∑ p∈orient l t,lift g p.2*lift f p.1*w (p.1*p.2) := by
    rw [orient,sum_filter,sum_product]
    unfold bilinear
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [gate,mul_ite,mul_zero,mul_comm j i]
  rw [hh,←sum_fiberwise_of_maps_to (g:=fun p : ℕ × ℕ => p.1*p.2) h]
  apply sum_congr rfl
  intro n hn
  rw [orientation hn]
  simp only [lift,ArithmeticFunction.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun p hp => by rw [(Nat.mem_divisorsAntidiagonal.mp hp).1];ring

theorem weigh_add (l t : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    weigh l t (f+g) w=weigh l t f w+weigh l t g w := by
  simp [weigh,lift,mul_add,sum_add_distrib]

theorem weigh_sub (l t : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    weigh l t (f-g) w=weigh l t f w-weigh l t g w := by
  simp [weigh,lift,mul_sub,sum_sub_distrib]

def mu (T : ℕ) := arithmeticCutoff T (ArithmeticFunction.moebius:ArithmeticFunction ℝ)
def smallVM (T : ℕ) := arithmeticCutoff T ArithmeticFunction.vonMangoldt
def restMu (T : ℕ) := (ArithmeticFunction.moebius:ArithmeticFunction ℝ)-mu T

theorem zeta_one (l t : ℕ) (f : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    bilinear l t (lift ArithmeticFunction.zeta) (lift f) w =
    bilinear l t (fun _ => 1) (lift f) w := by
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro m hm
  have he : m≠0 := Nat.ne_of_gt (mem_Icc.mp hm).1
  simp [lift,ArithmeticFunction.zeta_apply,he]

theorem identity (hl : T≤l) (w : ℕ → ℂ) :
    series (Ioc l t) id Prime.mangoldt w =
    bilinear l t logrow (lift (mu T)) w-
      bilinear l t (fun _ => 1) (lift (mu T*smallVM T)) w+
      bilinear l t (lift (vaughanSecondCoefficient T)) (lift (restMu T)) w := by
  have ht : weigh l t (smallVM T) w=0 := by
    apply sum_eq_zero
    intro n hn
    have he := hl.trans_lt (mem_Ioc.mp hn).1
    simp [lift,smallVM,he.not_ge]
  have hv := congrArg (fun f => weigh l t f w) (vaughan_identity T T)
  rw [←zeta_one,←convolution l t (mu T * smallVM T),←convolution l t (restMu T)]
  have hg : logrow = lift ArithmeticFunction.log := by
    funext n; simp [logrow,lift,ArithmeticFunction.log_apply]
  rw [hg,←convolution]
  simp only [weigh_add,weigh_sub] at hv
  unfold smallVM at ht
  rw [ht,zero_add] at hv
  unfold vaughanSecondCoefficient restMu smallVM mu
  rw [←mul_assoc]
  exact hv
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end
