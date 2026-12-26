import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup058
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup052

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutCoeff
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

theorem smallMu (T n : ℕ) : ‖lift (mu T) n‖≤1 := by
  rw [lift,Complex.norm_real,Real.norm_eq_abs,mu,arithmeticCutoff_apply]
  split
  · rw [ArithmeticFunction.intCoe_apply]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
  · simp

theorem smallRest (T n : ℕ) : ‖lift (restMu T) n‖≤1 := by
  rw [lift,Complex.norm_real,Real.norm_eq_abs,restMu]
  change |(ArithmeticFunction.moebius n:ℝ) - (if n≤T then (ArithmeticFunction.moebius n:ℝ) else 0)| ≤ 1
  split
  · simp
  rw [sub_zero]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))

theorem mu_support (h : lift (mu T) n ≠ 0) : n≤T := by
  by_contra he
  exact h (by simp [lift,mu,he])

theorem short_support (h : lift (mu T*smallVM T) n ≠ 0) : n≤T*T := by
  by_contra! he
  exact h (by rw [lift,mu,smallVM,arithmeticCutoff_mul_support T T n _ _ he];simp)

theorem rest_support (h : lift (restMu T) n ≠ 0) : T<n := by
  by_contra! he
  exact h (by simp [lift,restMu,mu,he])

theorem coef_support (h : lift (vaughanSecondCoefficient T) n ≠ 0) : T<n := by
  by_contra! he
  exact h (by simp [lift,vaughanSecondCoefficient_zero_of_le he])

open Mellin Real
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t : ι → ℕ}
open OAI.LargePrimeGaps
variable {X T : ι → ℕ}

theorem unit_cost (h : ∀ i m,‖z i m‖≤1) : SizeOn s t z :=
  ⟨_,s.fixed zero_lt_one,Eventually.of_forall fun i m _ => h i m⟩

theorem Window.log_cost (h : Window s X l t) (he : ∀ i m,0< m → ‖z i m‖≤log (m:ℝ)) :
    SizeOn s t z := by
  have hr := h.ends.2.rate.log_base ((h.ends.2.rate.grow zero_lt_one).eventually_ge_atTop 2)
  refine ⟨_,hr,Eventually.of_forall fun i m hm => ?_⟩
  obtain ⟨hl,ht⟩ := mem_Icc.mp hm
  exact (he _ _ hl).trans (log_le_log (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr ht))

theorem Window.logs (h : Window s X l t) : SizeOn s t (fun _ => logrow) := by
  apply h.log_cost
  intro i m hm
  rw [logrow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (log_nonneg (by exact_mod_cast hm))]

theorem Window.short (h : Window s X l t) (T : ι → ℕ) :
    SizeOn s t (fun i => lift (mu (T i)*smallVM (T i))) := by
  apply h.log_cost
  intro i m hm
  rw [lift,Complex.norm_real,Real.norm_eq_abs]
  exact vaughanShortCoefficient_abs_le _ _ _

theorem Window.second (h : Window s X l t) (T : ι → ℕ) :
    SizeOn s t (fun i => lift (vaughanSecondCoefficient (T i))) := by
  apply h.log_cost
  intro i m hm
  rw [lift,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (vaughanSecondCoefficient_nonneg _ _)]
  exact vaughanSecondCoefficient_le_log _ _
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutVaughan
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
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
  {i j k W Y l t : ι → ℕ}
open OAI.LargePrimeGaps
variable {X T : ι → ℕ}

theorem split_mu (hs : s.Ultra) (hT : Count s T (1/3)) :
    SplitOK s l t (fun _ => logrow) (fun i => lift (mu (T i))) := by
  intro j b hb ha
  refine ⟨le_trans (hs.order hb.rate hT.rate ?_) (by norm_num),Or.inr (Or.inr rfl)⟩
  filter_upwards [ha] with i hi
  obtain ⟨n,hn,hj,hv,_⟩ := hi
  exact Nat.cast_le.mpr ((log_range hn hj).1.trans (mu_support hv))

theorem split_short (hs : s.Ultra) (hT : Count s T (1/3)) :
    SplitOK s l t (fun _ _ => 1) (fun i => lift (mu (T i)*smallVM (T i))) := by
  intro j b hb ha
  refine ⟨le_trans (hs.order hb.rate (hT.mul hT).rate ?_) (by norm_num),Or.inr (Or.inl rfl)⟩
  filter_upwards [ha] with i hi
  obtain ⟨n,hn,hj,hv,_⟩ := hi
  exact Nat.cast_le.mpr ((log_range hn hj).1.trans (short_support hv))

theorem split_second (hs : s.Ultra) (ht : Window s X l t) (hT : Count s T (1/3)) :
    SplitOK s l t (fun i => lift (vaughanSecondCoefficient (T i)))
      (fun i => lift (restMu (T i))) := by
  intro j b hb ha
  have hu : 1/3+b≤1 := by
    apply hs.order (hT.mul hb).rate ht.ends.2.rate
    filter_upwards [ha] with i hi
    obtain ⟨n,hn,hj,_,m,_,hx,hv⟩ := hi
    exact Nat.cast_le.mpr ((Nat.mul_le_mul (coef_support hv).le (log_range hn hj).1).trans
      (mem_Ioc.mp hx).2)
  refine ⟨by linarith,Or.inl ?_⟩
  apply hs.order hT.rate ((hb.mul (s.c 2)).adjust (add_zero _)).rate
  filter_upwards [ha] with i hi
  obtain ⟨n,hn,hj,hv,_⟩ := hi
  exact Nat.cast_le.mpr ((rest_support hv).le.trans (log_range hn hj).2.1.le)

theorem prime (hs : s.Ultra) (ht : Window s X l t)
    (hc : Live s c false d u) (hg : Gap s c false d) :
    Power s c fun i => series (Ioc (l i) (t i)) id Prime.mangoldt := by
  let T := fun i => ⌈s.X i^(1/3:ℝ)+1⌉₊
  have hT : Count s T (1/3) := (s.rpower _).integer (by norm_num)
  obtain ⟨a,A,ha,hA,h₁⟩ := whole hs ht hc hg (unit_cost (fun i m => smallMu _ _))
    ht.logs (split_mu hs hT)
  obtain ⟨b,B,hb,hB,h₂⟩ := whole hs ht hc hg (ht.short T) (unit_cost (fun i m => norm_one.le))
    (split_short hs hT)
  obtain ⟨e,E,he,hE,h₃⟩ := whole hs ht hc hg (unit_cost (fun i m => smallRest _ _))
    (ht.second T) (split_second hs ht hT)
  refine ⟨_,_,max_lt (max_lt ha hb) he,(hA.add hB).add hE,?_⟩
  filter_upwards [h₁,h₂,h₃,hT.le ht.ends.1 (by norm_num)] with i h₁ h₂ h₃ hl F a hf ha
  rw [identity hl]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add (h₁ F a hf ha) (h₂ F a hf ha))) (h₃ F a hf ha))
end Cut
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.CutFinish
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
open Chart

theorem Pending.few (h : ScaleData s X H Z D) (hs : s.Ultra)
    (hg : Pending s X Z D W false) : Few s X Z D W := by
  intro P l t ha ht
  apply chart_short h ha
  intro J N d hn hj hd h₁ h₂ r hr hx c hc
  have hu : r.Ultra := by unfold Scale.Ultra;rw [hr];exact hs
  exact Cut.prime hu ⟨hx,by rw [hr];exact ht⟩ hc (hg P ha J N d hn hj hd h₁ h₂ hr hx hc)

structure Gaps (s : Scale ℕ) (X Z D : ℕ → ℕ) : Prop where
  direct : Pending s X Z D (fun i => mix (D i) (Z i)) false
  cushion : Pending s X Z D (fun i => Tw.cushion (D i) (Z i)) false
  triple : Pending s X Z D (fun i => coefficients (row (D i)) true (Z i)) true

theorem gaps (ht : ∀ {s : Scale ℕ} {X H Z D : ℕ → ℕ}, s.Ultra →
    ScaleData s X H Z D → Gaps s X Z D) :
    ChenMoving.claim := by
  apply reduce
  intro s X H Z D hs h
  exact ⟨(ht hs h).direct.few h hs,(ht hs h).cushion.few h hs,
    (ht hs h).triple.cubes h hs⟩

def Blocks (s : Scale ℕ) (D _Z : ℕ → ℕ) (W : ℕ → ℕ → ℝ) (σ : Bool) :=
  ∀ (J : ℕ → ℕ) (d : ℝ), (∀ᶠ i in s.l,J i∈bins (D i)) →
    Count s (fun i => 2^(J i)) d → 1/3≤d → d≤d0 →
    ∀ {t : Scale ℕ},t.l=s.l → (∀ i,t.X i=s.X i/24) →
    ∀ {E : ℕ → Rect.Domain} {N : ℕ → ℕ} {P : ℕ → ℝ} {b : ℝ},
      1/3≤b → b≤d →
      let V := fun i => group (D i) (W i) (J i)
      Rect.Work t E V σ N (fun _ => 4) P b (peak d) →
      Rect.Goal t E V σ N (fun _ => 4) P

theorem Blocks.pending {s : Scale ℕ} {X H Z D : ℕ → ℕ} {W : ℕ → ℕ → ℝ}
    (h : ScaleData s X H Z D) (hb : Blocks s D Z W σ) :
    Pending s X Z D W σ := by
  intro P hp J N d hn hj hd h₁ h₂ r hr hx c hc E b hl hu ht
  exact hb J d hj hd h₁ h₂ hr (fun i => by rw [h.base];exact hx i) hl hu (hc.work ht)

theorem boxes (ht : ∀ {s : Scale ℕ} {X H Z D : ℕ → ℕ}, s.Ultra →
    ScaleData s X H Z D →
      Blocks s D Z (fun i => mix (D i) (Z i)) false ∧
      Blocks s D Z (fun i => Tw.cushion (D i) (Z i)) false ∧
      Blocks s D Z (fun i => coefficients (row (D i)) true (Z i)) true) :
    ChenMoving.claim := by
  apply gaps
  intro s X H Z D hs h
  obtain ⟨h₁,h₂,h₃⟩ := ht hs h
  exact ⟨h₁.pending h,h₂.pending h,h₃.pending h⟩
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackCapacity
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
open Mellin
variable {D z j p R S : ℕ} {w : ℕ → ℝ} {r : Row} {u : Bool}

def room (j R S : ℕ) := ∃ a b : ℕ,a*b=j ∧ a≤R ∧ b≤S

theorem chain (h : coefficients r u z j≠0) :
    ∃ (k : ℕ) (p : Fin k → ℕ), (∀ i,p i∈(r.modulus z).primeFactors) ∧
      j=(∏ i,p i) ∧ RosserPacking.passes u r.D p := by
  let V := (r.modulus z).divisors
  let L := V.sup fun n : ℕ => n.primeFactors.card
  have hx : (rosser u (r.modulus z) r.D j:ℂ)≠0 := Complex.ofReal_ne_zero.mpr h
  rw [rosser_layers (r.squarefree z) u r.D L j (fun n hn _ =>
    le_sup (f:=fun n : ℕ => n.primeFactors.card) (s:=V) hn)] at hx
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hx
  have hh := right_ne_zero_of_mul hk
  unfold chainMass at hh
  obtain ⟨p,hp,hh⟩ := exists_ne_zero_of_sum_ne_zero hh
  refine ⟨k,p,Fintype.mem_piFinset.mp hp,?_⟩
  exact of_not_not fun hf => hh (ite_eq_right hf)

theorem factors (h : coefficients r u z j≠0)
    (hl : u=false → ∀ p∈(r.modulus z).primeFactors,p^2≤r.D)
    (a b : ℕ) (ha : a≤R) (hb : b≤S) (hd : a*b*r.D≤R*S) :
    room (a*b*j) R S := by
  obtain ⟨k,p,hp,he,hu⟩ := chain h
  have hc := passes_capacity p u hu (fun h i => hl h _ (hp i))
  have hg {v m : ℕ} {ps : List ℕ} (hh : capacity id m v ps) (x : ℕ) :
      capacity id (x*m) (x*v) ps := by
    induction ps generalizing v with
    | nil => trivial
    | cons q qs ih =>
      exact ⟨by rw [mul_assoc];exact Nat.mul_le_mul_left _ hh.1,
        by rw [mul_assoc]; exact ih hh.2⟩
  have ht := hg hc (a*b)
  rw [mul_one] at ht
  obtain ⟨l,t,hq,hl,hr⟩ := partition_factors id hd _ _ _ ha hb ht
  refine ⟨_,_,?_,hl,hr⟩
  have hm : (∏ i,p i)=(l++t).prod := by rw [←hq.prod_eq,List.prod_ofFn]
  rw [he,hm,List.prod_append,List.map_id,List.map_id]
  ring

theorem upper (h : coefficients r true z j≠0) (hR : 1≤R) (hS : 1≤S)
    (hd : r.D≤R*S) : room j R S := by
  simpa using factors h (by simp) 1 1 hR hS (by simpa using hd)

theorem small_prime (p D : ℕ) (h : p<(base D).stop) : p^2≤D := by
  have hl : (p:ℝ)<(D:ℝ)^(1/4:ℝ) := Nat.lt_ceil.mp h
  have hx := pow_lt_pow_left₀ hl (Nat.cast_nonneg p) (show 4≠0 by decide)
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg D)] at hx
  norm_num at hx
  have hd : p^4<D := by exact_mod_cast hx
  by_cases hp : p=0
  · simp [hp]
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (by decide : 2≤4)).trans hd.le

theorem lower (h : coefficients (base D) false z j≠0) (hR : 1≤R) (hS : 1≤S)
    (hd : D≤R*S) : room j R S := by
  have hl : false=false → ∀ p∈((base D).modulus z).primeFactors,p^2≤(base D).D :=
    fun _ p hp => small_prime _ _ (((base D).factors z p).mp hp).2.1
  simpa using factors h hl 1 1 hR hS (by simpa [base] using hd)
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackRows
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
open Mellin
variable {D z j p R S : ℕ} {w : ℕ → ℝ} {r : Row} {u : Bool}

theorem forced (h : marked D z p j≠0) (hp : p≤R) (hS : 1≤S)
    (hd : D≤R*S) : room j R S := by
  unfold marked promote at h
  split at h
  · rename_i hj
    have he : p*1*(row (D/p)).D≤R*S := by
      rw [mul_one]
      exact (Nat.mul_div_le D p).trans hd
    have hq := factors h (by simp) p 1 hp hS he
    rw [mul_one,Nat.mul_div_cancel' hj] at hq
    exact hq
  · contradiction

def Across (D z : ℕ) (w : ℕ → ℝ) :=
  ∀ R S,1≤R → pivot D≤R → 1≤S → D≤R*S → ∀ j∈live D w,room j R S

theorem cushion (D z : ℕ) : Across D z (Tw.cushion D z) :=
  fun _ _ hr _ hs hd _ hj => upper (r:=base D) (mem_filter.mp hj).2.2 hr hs hd

theorem switched (D z : ℕ) : Across D z (coefficients (row D) true z) :=
  fun _ _ hr _ hs hd _ hj => upper (mem_filter.mp hj).2.2 hr hs hd

theorem mixture (D z : ℕ) : Across D z (mix D z) := by
  intro R S hr hR hs hd j hj
  have ht := (mem_filter.mp hj).2.2
  by_cases hu : coefficients (base D) false z j≠0
  · exact lower hu hr hs hd
  rw [mix,not_not.mp hu,zero_sub,neg_ne_zero] at ht
  obtain ⟨p,hp,hh⟩ := exists_ne_zero_of_sum_ne_zero ht
  exact forced (right_ne_zero_of_mul hh) ((mem_filter.mp hp).2.le.trans hR) hs hd

def choose (R S j : ℕ) :=
  if h : room j R S then h.choose else 1

theorem chosen (h : room j R S) (hj : 0<j) :
    choose R S j * (j/choose R S j)=j ∧ 1≤choose R S j ∧ choose R S j≤R ∧
       1≤j/choose R S j ∧ j/choose R S j≤S := by
  rw [choose,dite_eq_left h]
  obtain ⟨v,he,h₁,h₂⟩ := h.choose_spec
  have hp := Nat.pos_of_ne_zero (left_ne_zero_of_mul (he.trans_ne hj.ne'))
  have hq := Nat.pos_of_ne_zero (right_ne_zero_of_mul (he.trans_ne hj.ne'))
  have hv : j/h.choose=v := by
    have hh := Nat.mul_div_cancel_left v hp
    rw [he] at hh
    exact hh
  rw [hv]
  exact ⟨he,hp,h₁,hq,h₂⟩
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackGroup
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
open Mellin
variable {D z j p R S : ℕ} {w : ℕ → ℝ} {r : Row} {u : Bool}
open Rect

def parts (R S : ℕ) (x : ℕ × ℕ) : Factors :=
  ⟨choose R S,fun j => j/choose R S j,2^x.1,2^x.1*2,2^x.2,2^x.2*2,
    pow_pos (by decide) _,pow_pos (by decide) _⟩

def code (R S j : ℕ) := (Nat.log 2 (choose R S j),Nat.log 2 (j/choose R S j))

def cells (R S : ℕ) (V : Finset ℕ) (x : ℕ × ℕ) := V.filter fun j => code R S j=x

structure Good (V : Finset ℕ) (R S : ℕ) : Prop where
  pack : ∀ j∈V,room j R S
  pos : ∀ j∈V,0<j
  odd : ∀ j∈V,j.Coprime 2

variable {V : Finset ℕ}

theorem Good.maps (h : Good V R S) :
    ∀ j∈V,code R S j ∈ bins R ×ˢ bins S := by
  intro j hj
  obtain ⟨_,hp,hr,ht,hs⟩ := chosen (h.pack _ hj) (h.pos _ hj)
  have le {a b : ℕ} (h : a≤b) : Nat.log 2 a∈bins b :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h))
  exact mem_product.mpr
    ⟨le hr,le hs⟩

theorem Good.valid (h : Good V R S) (x : ℕ × ℕ) :
    Valid (parts R S x) (cells R S V x) := by
  have ht : ∀ j∈cells R S V x,
      (parts R S x).left j * (parts R S x).right j=j ∧
      (parts R S x).left j∈Icc (parts R S x).lo (parts R S x).hi ∧
      (parts R S x).right j∈Icc (parts R S x).low (parts R S x).high := by
    intro j hj
    obtain ⟨hu,rfl⟩ := mem_filter.mp hj
    obtain ⟨he,h₁,_,h₂,_⟩ := chosen (h.pack _ hu) (h.pos _ hu)
    have ha {v : ℕ} (hv : 0<v) : v∈Icc (2^Nat.log 2 v) (2^Nat.log 2 v*2) := by
      refine mem_Icc.mpr ⟨Nat.pow_log_le_self 2 hv.ne',?_⟩
      simpa only [pow_succ] using (Nat.lt_pow_succ_log_self (by decide : 1<2) v).le
    exact ⟨he,ha h₁,ha h₂⟩
  exact ⟨fun _ hj => (ht _ hj).1,fun _ hj => (ht _ hj).2.1,fun _ hj => (ht _ hj).2.2,
    fun _ hj => h.odd _ (mem_filter.mp hj).1⟩

theorem combine {d : Domain} {σ : Bool} {X H A P B : ℝ}
    (h : Good V R S)
    (hh : ∀ x∈bins R ×ˢ bins S,II d (cells R S V x) σ X H A P B) :
    II d V σ X H A P ((bins R ×ˢ bins S).card * B) := by
  intro F a z w hz hw hb ha
  have he : Rect.sum d V σ F a X (fun m n j => z m*w n j) =
      ∑ x∈bins R ×ˢ bins S,
        Rect.sum d (cells R S V x) σ F a X (fun m n j => z m*w n j) := by
    simp only [sum_eq]
    rw [sum_comm (s:=bins R ×ˢ bins S)]
    refine sum_congr rfl fun m hm => ?_
    rw [sum_comm (s:=bins R ×ˢ bins S)]
    refine sum_congr rfl fun n hn => ?_
    exact (sum_fiberwise_of_maps_to h.maps _).symm
  rw [he,←nsmul_eq_mul]
  exact (norm_sum_le ..).trans (sum_le_card_nsmul _ _ _ (fun x hx =>
    hh x hx F a z w hz (fun _ _ hj => hw _ _ (mem_filter.mp hj).1) hb ha))
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackLevel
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
open Mellin Rect
variable {ι : Type*} {s : Scale ι} {D X H Z R S J N : ι → ℕ} {W : ι → ℕ → ℝ}
  {E : ι → Domain} {V : ι → Finset ℕ} {Q : ι → Factors} {σ : Bool}
  {A P : ι → ℝ} {b d u ξ x y ρ τ : ℝ}

theorem dyadic (hs : s.Ultra) (hr : Count s R x)
    (hj : ∀ᶠ i in s.l,J i∈bins (R i)) :
    ∃ y, 0≤y ∧ y≤x ∧ Count s (fun i => 2^(J i)) y := by
  refine hs.between (s.c 1).rate hr.rate ?_ ?_
  · exact Eventually.of_forall fun i => Nat.cast_le.mpr (Nat.one_le_pow _ _ (by decide))
  filter_upwards [hj,hr.pos] with i hi h
  have hl := Nat.le_of_lt_succ (mem_range.mp hi)
  exact Nat.cast_le.mpr ((Nat.pow_le_pow_right (by decide : 0<2) hl).trans
    (Nat.pow_log_le_self _ h.ne'))

theorem total (hs : s.Ultra) (hq : Split s V Q x y)
    (hl : Rect.Level s V d) (hn : ∀ᶠ i in s.l,(V i).Nonempty) :
    x+y=d := by
  obtain ⟨L,H,hL,hH,ht⟩ := hl.limits
  refine le_antisymm (hs.order (hq.lo.mul hq.low).rate hH.rate ?_)
    (hs.order hL.rate (hq.hi.mul hq.high).rate ?_)
  · filter_upwards [hn,ht,hq.valid] with i hi ht hh
    obtain ⟨j,hj⟩ := hi
    apply Nat.cast_le.mpr
    exact (Nat.mul_le_mul (mem_Icc.mp (hh.left j hj)).1 (mem_Icc.mp (hh.right j hj)).1).trans
      ((hh.prod j hj).le.trans (mem_Icc.mp (ht hj)).2)
  filter_upwards [hn,ht,hq.valid] with i hi ht hh
  obtain ⟨j,hj⟩ := hi
  apply Nat.cast_le.mpr
  exact (mem_Icc.mp (ht hj)).1.trans ((hh.prod j hj).ge.trans
    (Nat.mul_le_mul (mem_Icc.mp (hh.left j hj)).2 (mem_Icc.mp (hh.right j hj)).2))

theorem smaller {U : ι → Finset ℕ} (h : ∀ i,U i⊆V i)
    (hw : Work s E V σ N A P b u) (hl : Rect.Level s V d) :
    Work s E U σ N A P b u ∧ Rect.Level s U d := by
  obtain ⟨L,H,hL,hH,ht⟩ := hl.limits
  exact ⟨{hw with odd:=hw.odd.mono fun i hi _ hj => hi _ (h i hj)},
    ⟨⟨_,_,hL,hH,ht.mono fun i hi => Subset.trans (h i) hi⟩,hl.low,hl.high⟩⟩

theorem empty (h : ∀ᶠ i in s.l,¬(V i).Nonempty) : Goal s E V σ N A P := by
  refine ⟨0,_,zero_lt_one,s.fixed zero_lt_one,?_⟩
  filter_upwards [h] with i hi F a z w hz hw hb ha
  rw [sum_eq,not_nonempty_iff_eq_empty.mp hi]
  simp

theorem merge (h : ∀ᶠ i in s.l,Good (V i) (R i) (S i)) (hr : Count s R ρ)
    (hs : Count s S τ)
    (ht : ∀ j : ι → ℕ × ℕ,(∀ᶠ i in s.l,j i∈bins (R i) ×ˢ bins (S i)) →
      Goal s E (fun i => cells (R i) (S i) (V i) (j i)) σ N A P) :
    Goal s E V σ N A P := by
  let q := fun i j => II (E i) (cells (R i) (S i) (V i) j) σ (s.X i) (mesh (N i)) (A i) (P i)
  have hG : Count s (fun i => (bins (R i) ×ˢ bins (S i)).card) 0 := by
    simp only [bins,card_product,card_range]
    exact ((hr.log2 1).mul (hs.log2 1)).adjust (add_zero _)
  have hn := hG.pos.mono fun i hi => card_pos.mp hi
  obtain ⟨b,B,hb,hB,hq⟩ := Economy.every (q:=q) hn
    (fun _ _ _ _ h hh F a z w hz hw hf ha => (hh F a z w hz hw hf ha).trans h) ht
  refine ⟨_,_,by simpa using hb,hG.rate.mul hB,?_⟩
  filter_upwards [h,hq] with i hi hh using combine hi hh
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackLift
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
open Mellin Rect
variable {ι : Type*} {s : Scale ι} {D X H Z R S J N : ι → ℕ} {W : ι → ℕ → ℝ}
  {E : ι → Domain} {V : ι → Finset ℕ} {Q : ι → Factors} {σ : Bool}
  {A P : ι → ℝ} {b d u ξ x y ρ τ : ℝ}

def Handles (s : Scale ι) (σ : Bool) (b d u ρ τ : ℝ) :=
  ∀ {E : ι → Domain} {V : ι → Finset ℕ} {N : ι → ℕ} {A P : ι → ℝ}
      {Q : ι → Factors} {x y : ℝ},
    0≤x → x≤ρ → 0≤y → y≤τ → x+y=d →
      Work s E V σ N A P b u → Split s V Q x y → Goal s E V σ N A P

theorem accept (hu : s.Ultra) (h : ∀ᶠ i in s.l,Good (V i) (R i) (S i))
    (hr : Count s R ρ) (hs : Count s S τ)
    (hw : Work s E V σ N A P b u) (hl : Rect.Level s V d)
    (hc : Handles s σ b d u ρ τ) : Goal s E V σ N A P := by
  apply merge h hr hs
  intro j hj
  let U := fun i => cells (R i) (S i) (V i) (j i)
  let Q := fun i => parts (R i) (S i) (j i)
  rcases hu.either (fun i => (U i).Nonempty) with hn|hn
  · obtain ⟨x,hx,h₁,hk⟩ := dyadic (J:=fun i => (j i).1) hu hr
      (hj.mono fun i hi => (mem_product.mp hi).1)
    obtain ⟨y,hy,h₂,hm⟩ := dyadic (J:=fun i => (j i).2) hu hs
      (hj.mono fun i hi => (mem_product.mp hi).2)
    have ht : Split s U Q x y := ⟨h.mono (fun i hi => hi.valid (j i)),hk,
      (hk.mul (s.c 2)).adjust (add_zero _),hm,(hm.mul (s.c 2)).adjust (add_zero _)⟩
    obtain ⟨hw',hl'⟩ := smaller (U:=U) (fun _ => filter_subset _ _) hw hl
    exact hc hx h₁ hy h₂ (total hu ht hl' hn) hw' ht
  · exact empty hn

theorem bins_ok (ha : ∀ᶠ i in s.l,Across (D i) (Z i) (W i))
    (hd : Count s D d0) (hp : Count s (fun i => pivot (D i)) (2/3*d0))
    (hρ : 2/3*d0<ρ) (ht : ρ<d0) (J : ι → ℕ) :
    ∃ R S : ι → ℕ, Count s R ρ ∧ Count s S (d0-ρ) ∧
      ∀ᶠ i in s.l,Good (group (D i) (W i) (J i)) (R i) (S i) := by
  let R := fun i => ⌈s.X i^ρ+1⌉₊
  let S := fun i => D i/R i+1
  have hr : Count s R ρ := (s.rpower _).integer (by linarith [d0_pos])
  have hs : Count s S (d0-ρ) := ((hd.div hr ht).add (s.c 1)).adjust (max_eq_left (by linarith))
  refine ⟨R,S,hr,hs,?_⟩
  filter_upwards [ha,hr.pos,hp.le hr hρ] with i ha hr hp
  have hh : D i≤R i*S i := by
    unfold S
    rw [Nat.mul_succ]
    have ht := Nat.mod_add_div (D i) (R i)
    have hq := Nat.mod_lt (D i) hr
    omega
  exact ⟨fun _ hj => ha _ _ hr hp (Nat.succ_pos _) hh _ (group_sub _ hj),
    fun _ hj => (mem_Icc.mp (mem_filter.mp (group_sub _ hj)).1).1,
    fun _ hj => (mem_filter.mp (group_sub _ hj)).2.1.symm⟩

theorem handles (hu : s.Ultra) (ha : ∀ᶠ i in s.l,Across (D i) (Z i) (W i))
    (hd : Count s D d0) (hp : Count s (fun i => pivot (D i)) (2/3*d0))
    (hw : Work s E (fun i => group (D i) (W i) (J i)) σ N A P b u)
    (hl : Rect.Level s (fun i => group (D i) (W i) (J i)) d)
    (hb : 1/3≤b) (he : b≤d0) (h : ∃ η : ℝ,0<η ∧
      ∀ ξ : ℝ,0<ξ → ξ<η → Handles s σ b d u (b-ξ) (d0-b+ξ)) :
    Goal s E (fun i => group (D i) (W i) (J i)) σ N A P := by
  obtain ⟨η,hη,ht⟩ := h
  have hx : 0<b-2/3*d0 := by norm_num [d0];linarith
  obtain ⟨ξ,hξ,h⟩ := exists_between (lt_min hη hx)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨R,S,hr,hs,hg⟩ := bins_ok ha hd hp (show 2/3*d0<b-ξ by linarith)
    (by linarith) J
  exact accept hu hg hr (hs.adjust (by ring)) hw hl (ht ξ hξ h₁)
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackFinish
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
open Mellin Rect
variable {ι : Type*} {s : Scale ι} {D X H Z R S J N : ι → ℕ} {W : ι → ℕ → ℝ}
  {E : ι → Domain} {V : ι → Finset ℕ} {Q : ι → Factors} {σ : Bool}
  {A P : ι → ℝ} {b d u ξ x y ρ τ : ℝ}

def Enough (σ : Bool) (b d : ℝ) :=
  ∃ η : ℝ,0<η ∧ ∀ ξ : ℝ,0<ξ → ξ<η →
    ∀ (s : Scale ℕ),s.Ultra → Handles s σ b d (peak d) (b-ξ) (d0-b+ξ)

def Request (σ : Bool) := ∀ b d : ℝ,1/3≤b → b≤d → d≤d0 → Enough σ b d

theorem ready {s : Scale ℕ} {X H Z D : ℕ → ℕ} {W : ℕ → ℕ → ℝ}
    (hs : s.Ultra) (h : ScaleData s X H Z D)
    (ha : ∀ i,Across (D i) (Z i) (W i)) (ht : Request σ) :
    Blocks s D Z W σ := by
  intro J d hj hd h₁ h₂ r hr hx E N P b hb he V hw
  have hn : r.Ultra := by unfold Scale.Ultra;rw [hr]; exact hs
  have hy := h.loc_rate
  have hx' : r=⟨s.l,fun i => loc (X i),hy.grow zero_lt_one⟩ := by
    cases r
    simp only [Scale.mk.injEq]
    exact ⟨hr,funext fun i => (hx i).trans (by rw [h.base];rfl)⟩
  obtain ⟨η,hη,hh⟩ := ht b d hb he h₂
  subst r
  exact handles hn (Eventually.of_forall ha) (h.divisor.rate.change hy)
    (h.middle.rate.change hy) hw (group_level (hd.rate.change hy) h₁ h₂) hb
    (he.trans h₂) ⟨η,hη,fun ξ hξ hl => hh ξ hξ hl _ hn⟩

theorem result (ht : ∀ σ,Request σ) : ChenMoving.claim := by
  apply boxes
  intro s X H Z D hs h
  exact ⟨ready hs h (fun _ => mixture _ _) (ht false),
    ready hs h (fun _ => cushion _ _) (ht false),ready hs h (fun _ => switched _ _) (ht true)⟩

theorem edges {x y : ℝ} (h₁ : 1/3≤b) (h₂ : b≤d) (h₃ : d≤d0)
    (_ht : 0<ξ) (hx : x≤b-ξ) (hy : y≤d0-b+ξ) (he : x+y=d) :
    ξ≤b-x ∧ b-x≤d0-d+ξ ∧ ξ≤y ∧ y≤1/6+ξ ∧ 1/6-ξ≤x ∧
    (1-2*d)-(b-x)≥1-2*d0-ξ ∧ 0<peak d := by
  have hh : d0<1/2 := d0_small
  unfold peak
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackFree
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
open Mellin Rect
variable {ι : Type*} {s : Scale ι} {D X H Z R S J N : ι → ℕ} {W : ι → ℕ → ℝ}
  {E : ι → Domain} {V : ι → Finset ℕ} {Q : ι → Factors} {σ : Bool}
  {A P : ι → ℝ} {b d u ξ x y ρ τ : ℝ}
variable {F e α : ℝ} {T Y : ι → ℕ}

def Cutoff (D Y T : ℕ) (w : ℕ → ℝ) :=
  ∀ j∈live D w,j≤Y ∧
    ∀ R S,1≤R → T≤R → 1≤S → Y≤R*S → room j R S

theorem direct (hs : s.Ultra) (hb : 1/3≤b) (hd : b≤d) (hu : d≤F)
    (hξ : 0<ξ) (hj : 3*ξ<1+b-3*F) (hp : 2*ξ+2*F-d-b<2*u) :
    Handles s σ b d u (b-ξ) (F-b+ξ) := by
  intro E V N A P Q x y hx h₁ _ h₂ he hw hq
  have hz : Tower.Zone b x y := ⟨hb,hx,by linarith,by linarith,by linarith⟩
  refine Tower.complete hs hw hq hz (lt_min ?_ ?_)
  · have ht := min_le_left (b-x) (b-1/3)
    unfold Tower.loss
    linarith
  · have ht := min_le_left (b-x) (b-1/3)
    unfold Tower.loss
    linarith

theorem can_pack (h : ∀ᶠ i in s.l,Cutoff (D i) (Y i) (T i) (W i))
    (hy : Count s Y F) (ht : Count s T α)
    (ha : 0≤α) (hρ : α<ρ) (he : ρ<F) (J : ι → ℕ) :
    ∃ R S : ι → ℕ, Count s R ρ ∧ Count s S (F-ρ) ∧
      ∀ᶠ i in s.l,Good (group (D i) (W i) (J i)) (R i) (S i) := by
  let R := fun i => ⌈s.X i^ρ+1⌉₊
  let S := fun i => Y i/R i+1
  have hr : Count s R ρ := (s.rpower _).integer (ha.trans hρ.le)
  have hs : Count s S (F-ρ) := ((hy.div hr he).add (s.c 1)).adjust
    (max_eq_left (by linarith))
  refine ⟨R,S,hr,hs,?_⟩
  filter_upwards [h,hr.pos,ht.le hr hρ] with i h hr ht
  have hh : Y i≤R i*S i := by
    unfold S
    rw [Nat.mul_succ]
    have hu := Nat.mod_add_div (Y i) (R i)
    have hq := Nat.mod_lt (Y i) hr
    omega
  exact ⟨fun _ hj => (h _ (group_sub _ hj)).2 _ _ hr ht (Nat.succ_pos _) hh,
    fun _ hj => (mem_Icc.mp (mem_filter.mp (group_sub _ hj)).1).1,
    fun _ hj => (mem_filter.mp (group_sub _ hj)).2.1.symm⟩

end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackFlexible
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
open Mellin Rect
variable {ι : Type*} {s : Scale ι} {D X H Z R S J N : ι → ℕ} {W : ι → ℕ → ℝ}
  {E : ι → Domain} {V : ι → Finset ℕ} {Q : ι → Factors} {σ : Bool}
  {A P : ι → ℝ} {b d u ξ x y ρ τ : ℝ}
variable {F e α : ℝ} {T Y : ι → ℕ}

theorem packed (hs : s.Ultra) (ha : 0≤α) (hα : α<b)
    (h : ∀ᶠ i in s.l,Cutoff (D i) (Y i) (T i) (W i))
    (hy : Count s Y F) (ht : Count s T α)
    (hw : Work s E (fun i => group (D i) (W i) (J i)) σ N A P b u)
    (hl : Rect.Level s (fun i => group (D i) (W i) (J i)) d)
    (hb : 1/3≤b) (hd : b≤d) (hF : 3*F<1+b) (hu : d≤F → 2*F-d-b<2*u) :
    Goal s E (fun i => group (D i) (W i) (J i)) σ N A P := by
  rcases hs.either (fun i => (group (D i) (W i) (J i)).Nonempty) with hn|hn
  · have he : d≤F := by
      obtain ⟨L,_,hL,_,hv⟩ := hl.limits
      apply hs.order hL.rate hy.rate
      filter_upwards [hn,h,hv] with i hn h hv
      obtain ⟨j,hj⟩ := hn
      exact Nat.cast_le.mpr ((mem_Icc.mp (hv hj)).1.trans (h j (group_sub _ hj)).1)
    have hu := hu he
    have hx : 0< min (b-α) (min ((1+b-3*F)/3) ((2*u-(2*F-d-b))/2)) := by
      apply lt_min <;> [linarith;apply lt_min <;> linarith]
    obtain ⟨ξ,hξ,hb'⟩ := exists_between hx
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb'
    obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₂
    obtain ⟨R,S,hr,hS,hg⟩ := can_pack h hy ht ha (show α<b-ξ by linarith)
      (by linarith) J
    exact accept hs hg hr (hS.adjust (by ring)) hw hl (direct hs hb hd he hξ
      (by linarith) (by linarith))
  · exact empty hn

def pwr (F d : ℝ) := (1/2-d)-min ((1/2-d)/4) ((4/3-3*F)/8)

theorem pwr_bound (hF : F<4/9) (hd : d≤d0) :
    0<pwr F d ∧ pwr F d+d<1/2 ∧ (1/2-d)/2<pwr F d := by
  have := d0_small
  unfold pwr
  rw [min_def]
  split_ifs <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem pwr_ok (hF : F<4/9) (hb : 1/3≤b) (hd : d≤F) :
    2*F-d-b<2*pwr F d := by
  unfold pwr
  linarith only [hF,hb,hd,min_le_right ((1/2-d)/4) ((4/3-3*F)/8)]


end Pack
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PackGrant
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

structure Flexible (s : Scale ι) (D : ι → ℕ) (W : ι → ℕ → ℝ) (F : ℝ) : Prop where
  small : F<4/9
  avail : ∃ (p : ℝ) (Y T : ι → ℕ),0≤p ∧ p<1/3 ∧ Count s Y F ∧ Count s T p ∧
    ∀ᶠ i in s.l,Cutoff (D i) (Y i) (T i) (W i)

theorem Flexible.restrict {t : Scale ι} (h : Flexible s D W F) (ht : t.Finer s) :
    Flexible t D W F := by
  obtain ⟨p,Y,T,ha,hp,hy,hu,hz⟩ := h.avail
  exact ⟨h.small,p,Y,T,ha,hp,hy.restrict ht,hu.restrict ht,hz.filter_mono ht.le⟩

theorem grant (hs : s.Ultra) (hf : Flexible s D W F) (h : ScaleData s X H Z D) (ha : Allowed s X Z D P W)
    (ht : ∀ (J N : ι → ℕ) (d : ℝ), Count s N (1/3) →
      (∀ᶠ i in s.l,J i∈bins (D i)) → Count s (fun i => 2^(J i)) d →
      1/3≤d → d≤d0 →
      ∀ {t : Scale ι},t.l=s.l → (∀ i,t.X i=loc (X i)) →
      let c := fun i => chart (X i) (D i) (P i) (W i) σ (J i) (N i) (s.X i ^ (-pwr F d))
      Chart.Live t c σ d (pwr F d) → Chart.Gap t c σ d → Chart.Power t c (fun i => series (U i) (n i) (f i))) :
    Short s X D P W σ U n f := by
  intro J N d hn hb hj h₁ h₂
  have hy := h.loc_rate
  let t : Scale ι := ⟨s.l,fun i => loc (X i),hy.grow zero_lt_one⟩
  let c := fun i => chart (X i) (D i) (P i) (W i) σ (J i) (N i) (s.X i ^ (-pwr F d))
  have hc : Chart.Live t c σ d (pwr F d) := by
    refine ⟨hn.rate.change hy,(s.rpower _).change hy,(ha.period h).rate.change hy,
      fun _ => rfl,fun _ => rfl,?_,group_level (hj.rate.change hy) h₁ h₂,(pwr_bound hf.small h₂).2.2⟩
    exact ha.mono fun i hi => hi.chart_sound _ _ _ _
  have hu : t.Ultra := hs
  have hG : Chart.Gap t c σ d := by
    intro E b hl hu' hw
    obtain ⟨p,Y,T,ha,hp,hy',ht,hg⟩ := hf.avail
    exact packed hu ha (hp.trans_le hl) (D:=D) (W:=W) (J:=J) hg (hy'.rate.change hy)
      (ht.rate.change hy) (hc.work hw) (group_level (hj.rate.change hy) h₁ h₂) hl hu'
      (by linarith only [hf.small,hl]) (pwr_ok hf.small hl)
  obtain ⟨b,B,hb',hB,ht'⟩ := ht J N d hn hb hj h₁ h₂ (t:=t) rfl (fun _ => rfl) hc hG
  refine ⟨_,(pwr_bound hf.small h₂).1,(pwr_bound hf.small h₂).2.1,b,B,hb',Rate.recover hy hB,?_⟩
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
