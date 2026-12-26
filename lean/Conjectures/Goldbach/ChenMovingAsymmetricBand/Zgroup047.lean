import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup046

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BackNear
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
open ChenMoving.Box
namespace Single
structure Geo (r : Ranges) (X Z A : ℝ) : Prop where
  unit : Bal.Unit r
  xp : 0<X
  zp : 0<Z
  np : 0<r.n₀
  amp : 1≤A
  lower : X≤((r.m₀*r.n₀:ℕ):ℝ)
  log : Real.log (r.y/X)<2*π
  high : (r.y:ℝ) ≤ A*X
  zlow : Z*r.m₁ ≤ A*(r.lo:ℝ)
  zhigh : (r.hi:ℝ) ≤ Z*r.m₀

variable {U : Finset Dot} {r : Ranges} {H N : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : ℕ → ℕ → ℕ → ℂ}

theorem Geo.z (g : Geo r X Z A) (hp : r.InRow 0 p) :
    0<(p.chart X 0).z ∧ (p.chart X 0).z<Z ∧ Z≤A*(p.chart X 0).z := by
  have hm := hp.m
  have hs := Dot.step_pos hp.toValid
  have ha := zero_lt_one.trans_le g.amp
  simp only [Dot.chart]
  refine ⟨by positivity,?_,?_⟩
  · exact (div_lt_iff₀ (by positivity)).mpr
      (((Nat.cast_le.mpr hp.rstep).trans g.zhigh).trans_lt
        (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (mem_Ioc.mp hp.mIn).1) g.zp))
  · rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ioc.mp hp.mIn).2) g.zp.le).trans
      (g.zlow.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp.lstep) ha.le))

theorem Geo.x (g : Geo r X Z A) (hp : r.InRow 0 p) :
    1≤(p.chart X 0).x ∧ (p.chart X 0).x≤r.y/X ∧ (p.chart X 0).x≤A := by
  have ht : (p.m:ℝ)*p.n≤r.y := by exact_mod_cast hp.base
  exact ⟨(one_le_div g.xp).mpr (g.lower.trans (by exact_mod_cast hp.small)),
    div_le_div_of_nonneg_right ht g.xp.le,(div_le_iff₀ g.xp).mpr (ht.trans g.high)⟩

def tolerance (A h : ℝ) := 9*A*h

structure Close (B : ℝ) (p q : Dot) : Prop where
  n : |log q.n-log p.n|≤B
  r : |log q.r-log p.r|≤B
  c : |log q.c-log p.c|≤B
  m : |log q.m-log p.m|≤B


end Single
end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}

def locX (X : ℝ) (p : Dot) := log ((p.m:ℝ)*p.n/X)
def locZ (p : Dot) := (p.step:ℝ)/p.m
def locW (o : ℝ) (p : Dot) := o+log ((p.r:ℝ)/p.n)
def lval (j : ℕ) (p : Dot) := (p.shift j).m*p.n
def rval (j k : ℕ) (p : Dot) := (p.shift j).m*(p.v (k+1))

theorem right_eq (hp : Dot.Valid (k+1) p) (hx : 0<X) (o : ℝ) :
    right o (locX X p) (locW o p) k = log ((p.m:ℝ)*p.v (k+1)/X) := by
  have hn := hp.n
  have hr := hp.r
  have hm := hp.m
  rw [right,locX,soft,bump,locW,show o+log ((p.r:ℝ)/p.n)+log (k+1:ℕ)-o =
    log ((p.r:ℝ)/p.n)+log (k+1:ℕ) by ring,exp_add,exp_log (by positivity),
    exp_log (by positivity),←log_mul (by positivity) (by positivity)]
  rw [Dot.v]
  congr 1
  push_cast;field_simp

theorem term_eq (hp : Dot.Valid (k+1) p) (hx : 0<X) (o : ℝ) (j : ℕ)
    (F : Finset ℤ) (a : ℤ → ℂ) :
    actual F a o (locX X) locZ (locW o) (p,k) j =
      Dot.value F a a (k+1) X (p.shift j) := by
  unfold actual realTerm
  rw [right_eq hp hx]
  exact hp.corr F a a hx j

structure Site (r : Ranges) (J H : ℕ) (X : ℝ) : Prop where
  pos : 0<X
  fit : r.Positioned H X
  flat : Bal.Unit r
  size : 0<r.m₀
  hi : 0<r.hi
  short : r.hi*J≤r.m₀
  cover : log ((2*r.y:ℕ)/X)<2*π

theorem Site.loc (s : Site r J H X) (hp : r.InRow k p) :
    0≤locX X p ∧ locX X p<2*π := by
  have hx := s.pos
  have hm := hp.m
  have hn := hp.n
  constructor
  · apply log_nonneg
    apply (one_le_div hx).mpr
    exact s.fit.low.trans (by exact_mod_cast hp.small)
  · apply lt_of_le_of_lt _ s.fit.log
    apply log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hp.base) hx.le

theorem Site.bound (s : Site r J H X) (hp : r.InRow k p) (hj : j≤J) :
    (p.shift j).m ≤ 2*r.m₁ := by
  have h := (Nat.mul_le_mul hp.rstep hj).trans s.short
  have hi := mem_Ioc.mp hp.mIn
  unfold Dot.shift
  simp only
  omega

theorem Site.cut (s : Site r J H X) {y : ℕ} (hy : 0<y) (hb : y≤2*r.y) :
    log (y/X)<2*π :=
  (log_le_log (div_pos (by positivity) s.pos)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) s.pos.le)).trans_lt s.cover

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}

def mult (r : Ranges) := tau (2*r.y+2)*tau (2*r.y+2)

theorem div_count {n : Dot → ℕ} (s : Site r J H X)
    (hu : ∀ p∈U,r.InRow k p) (hj : j≤J)
    (hn : ∀ p∈U,2<n p ∧ n p≤r.n₁)
    (hi : ∀ p∈U,∀ q∈U,p.r=q.r → n p=n q → p.n=q.n)
    (hd : ∀ p∈U,p.r∣(p.shift j).m*n p-2) (x : ℕ) :
    (U.filter (fun p => (p.shift j).m*n p=x)).card ≤ mult r := by
  by_cases ht : x≤2*r.y
  · apply le_trans _ (Nat.mul_le_mul (tau_bound (2*r.y+2) x (by omega))
      (tau_bound (2*r.y+2) (x-2) (by omega)))
    rw [←card_product]
    apply card_le_card_of_injOn (fun p : Dot => (n p,p.r))
    · intro p hp
      obtain ⟨h,rfl⟩ := mem_filter.mp hp
      have hb := (hn _ h).1.trans_le (Nat.le_mul_of_pos_left _ ((hu _ h).toValid.shift j).m)
      have hw := Nat.zero_lt_of_lt hb
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,hw.ne'⟩,
        Nat.mem_divisors.mpr ⟨hd p h,by omega⟩⟩
    · intro p hp q hq he
      obtain ⟨hp,h₁⟩ := mem_filter.mp hp
      obtain ⟨hq,h₂⟩ := mem_filter.mp hq
      obtain ⟨he,hr⟩ := Prod.mk.inj he
      have hm : (p.shift j).m=(q.shift j).m :=
        Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (hn _ hq).1) (by rw [←h₂,←he] at h₁;rw [←he];exact h₁)
      obtain ⟨ha,hb⟩ := s.flat.flat (hu p hp)
      obtain ⟨hc,hd⟩ := s.flat.flat (hu q hq)
      simp only [Dot.shift,Dot.step,ha,hb,hc,hd,hr] at hm
      exact Dot.ext (Nat.add_right_cancel hm) (hi _ hp _ hq hr he) hr
        (ha.trans hc.symm) (hb.trans hd.symm)
  · have h : U.filter (fun p => (p.shift j).m*n p=x)=∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp',rfl⟩ := mem_filter.mp hp
      exact ht ((Nat.mul_le_mul (s.bound (hu _ hp') hj) (hn p hp').2).trans_eq (mul_assoc ..))
    rw [h,card_empty];exact Nat.zero_le _

theorem lcount (s : Site r J H X) (hu : ∀ p∈U,r.InRow k p) (hj : j≤J) (x : ℕ) :
    (U.filter (fun p => lval j p=x)).card≤ mult r :=
  div_count (n:=Dot.n) s hu hj (fun _ hp => ⟨(hu _ hp).thick,(mem_Icc.mp (hu _ hp).nIn).2⟩)
    (fun _ _ _ _ _ he => he) (fun p hp => dvd_trans (dvd_mul_right ..)
      ((hu p hp).toValid.shift j).left) x

theorem rcount (s : Site r J H X) (hu : ∀ p∈U,r.InRow (k+1) p) (hj : j≤J) (x : ℕ) :
    (U.filter (fun p => rval j k p=x)).card≤ mult r :=
  div_count (n:=Dot.v (k+1)) s hu hj
    (fun _ hp => ⟨(hu _ hp).thick.trans_le (Nat.le_add_right ..),(mem_Icc.mp (hu _ hp).vIn).2⟩)
    (fun _ _ _ _ h he => by simp [Dot.v,h] at he;exact he)
    (fun p hp => dvd_trans (dvd_mul_right ..) ((hu p hp).toValid.shift j).right) x

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}

def pack (S : Finset ℕ) (V : ℕ → Finset Dot) :=
  S.biUnion (fun k => V (k+1) ×ˢ {k})

theorem mem_pack {p : Dot×ℕ} : p∈pack S V ↔ p.2∈S ∧ p.1∈V (p.2+1) := by
  rcases p with ⟨p,k⟩;simp [pack]

theorem pack_sum (S : Finset ℕ) (V : ℕ → Finset Dot) (g : Dot×ℕ → ℝ) :
    (∑ p∈pack S V,g p) = ∑ k∈S,∑ p∈V (k+1),g (p,k) := by
  have hd : (S:Set ℕ).PairwiseDisjoint (fun k => V (k+1) ×ˢ ({k}:Finset ℕ)) := by
    intro i _ j _ h
    rw [Function.onFun,disjoint_left]
    simp only [mem_product,mem_singleton]
    rintro x ⟨_,hi⟩ ⟨_,hj⟩
    exact h (hi.symm.trans hj)
  rw [pack,sum_biUnion hd]
  exact sum_congr rfl fun k _ => by simp

theorem pack_count (S : Finset ℕ) {g : Dot×ℕ → ℕ} (x : ℕ)
    (h : ∀ k∈S, ((V (k+1)).filter fun p => g (p,k)=x).card≤ mult r) :
    ((pack S V).filter fun p => g p=x).card ≤ mult r*S.card := by
  have hd : ∀ k∈S, ((pack S V).filter (fun p => g p=x) |>.filter (fun p => p.2=k)).card≤ mult r := by
    intro k hk
    apply le_trans _ (h k hk)
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₃⟩ := mem_filter.mp h₁
      rw [←h₂]
      exact mem_filter.mpr ⟨(mem_pack.mp h₁).2,h₃⟩
    · intro p hp q hq he
      exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  exact card_le_mul_card_image_of_maps_to
    (fun p hp => (mem_pack.mp (mem_filter.mp hp).1).1) _ hd

structure Rows (r : Ranges) (f : ℕ → ℕ → ℕ → Prop) (V : ℕ → Finset Dot) : Prop where
  rows : ∀ k, Dot.Rows (V k) k r.m₀ r.m₁ (Hit.same k f)
  info : ∀ k,∀ p∈V k,r.InRow k p

theorem Rows.sub (h : Rows r f V) (hu : Bal.Unit r) (S : Finset ℕ) :
    pack S V ⊆ V 0 ×ˢ S := by
  intro p hp
  obtain ⟨hk,hp'⟩ := mem_pack.mp hp
  obtain ⟨⟨hf,_⟩,hl,hr,hv⟩ := (h.rows _ _).mp hp'
  obtain ⟨h₁,h₂⟩ := hu.flat (h.info _ _ hp')
  refine mem_product.mpr ⟨(h.rows _ _).mpr ⟨⟨hf,?_⟩,hl,hr,
    ⟨hv.m,hv.n,hv.r,hv.s,hv.t,hv.left,?_,hv.thick⟩⟩,hk⟩
  · simpa [h₁,h₂] using hf
  · simpa [Dot.v,h₁,h₂] using hv.left

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}

theorem cloud {α : Type*} {U : Finset α} {C : ℕ} {x : α → ℝ} {n : α → ℕ}
    (s : Site r J H X) (hb : ∀ p∈U,0<n p ∧ n p≤2*r.y)
    (he : ∀ p∈U,x p=log (n p/X)) (hc : ∀ i : ℕ,(U.filter (fun p => n p=i)).card≤C) :
    Cloud U x n X (2*r.y) C :=
  ⟨s.pos,hb,he,fun p hp => by rw [he p hp];exact s.cut (hb p hp).1 (hb p hp).2,hc⟩

theorem Site.lval (s : Site r J H X) (hp : r.InRow k p) (hj : j≤J) :
    0<Edge.lval j p ∧ Edge.lval j p≤2*r.y :=
  ⟨Nat.mul_pos (hp.toValid.shift j).m hp.n,
    (Nat.mul_le_mul (s.bound hp hj) (mem_Icc.mp hp.nIn).2).trans_eq (mul_assoc ..)⟩

theorem Site.rval (s : Site r J H X) (hp : r.InRow (k+1) p) (hj : j≤J) :
    0<Edge.rval j k p ∧ Edge.rval j k p≤2*r.y :=
  ⟨Nat.mul_pos (hp.toValid.shift j).m hp.toValid.pv,
    (Nat.mul_le_mul (s.bound hp hj) (mem_Icc.mp hp.vIn).2).trans_eq (mul_assoc ..)⟩

theorem Site.trace_cloud (s : Site r J H X) (hu : ∀ p∈U,r.InRow 0 p) (j : ℕ) (hj : j∈range J) :
    ∃ n,Cloud U (fun p => locX X p+move (locZ p) j) n X (2*r.y) (mult r) := by
  have hj := (mem_range.mp hj).le
  exact ⟨Edge.lval j,cloud s (fun _ h => s.lval (hu _ h) hj)
    (fun _ h => Dot.shifted_log s.pos (hu _ h).m (hu _ h).n j) (lcount s hu hj)⟩

theorem Site.clouds (s : Site r J H X) (hu : Rows r f V) (S : Finset ℕ) (o : ℝ) :
    Actual (pack S V) (locX X) locZ (locW o) J (2*r.y) (mult r*S.card) o X := by
  have ht (p) (hp : p∈pack S V) := hu.info _ _ (mem_pack.mp hp).2
  constructor <;> intro j hj
  · have hj := (mem_range.mp hj).le
    refine ⟨fun p => Edge.lval j p.1,cloud s (fun p h => s.lval (ht p h) hj)
      (fun p h => Dot.shifted_log s.pos (ht p h).m (ht p h).n j) ?_⟩
    exact fun i => pack_count S i (fun k _ => lcount s (hu.info (k+1)) hj i)
  · have hj := (mem_range.mp hj).le
    refine ⟨fun p => Edge.rval j p.2 p.1,cloud s (fun p h => s.rval (ht p h) hj) ?_ ?_⟩
    · intro p h
      rw [right_eq (ht p h).toValid s.pos]
      exact Dot.shifted_log s.pos (ht p h).m (ht p h).toValid.pv j
    · exact fun i => pack_count S i (fun k _ => rcount s (k:=k) (hu.info (k+1)) hj i)

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}
variable {R : Finset Hit} {w : ℕ → ℕ → ℕ → ℂ}

def piece (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ) (J H B k : ℕ) (p : Dot) :=
  Dot.localSum F a a (k+1) X (Dot.cutoff J H) (Dot.cutoff J B) p

theorem slide (s : Site r J H X) (hv : Rows r f V)
    (hf : Hit.Family R H r.m₁ f) (ho : ∀ n r s, f n r s → r.Coprime 2)
    (hw : ∀ n r s,f n r s → ‖w n r s‖≤1)
    (F : Finset ℤ) (a : ℤ → ℂ) (k : ℕ) :
    (J:ℝ)*‖Hit.layerSum R F a X w (k+1)‖ ≤
      ∑ p∈V (k+1),‖piece F a X J H r.m₁ k p‖ := by
  have ht (p) (hp : p∈V (k+1)) : r.m₀+p.step*J≤H := by
    have hm := (Nat.mul_le_mul_right J (hv.info _ _ hp).rstep).trans s.short
    have := s.fit.lowM
    omega
  let z := Dot.weight (Hit.coeff (k+1) w)
  have hz (p) (hp : p∈V (k+1)) : ‖z p‖≤1 := by
    obtain ⟨⟨h₁,h₂⟩,_⟩ := (hv.rows _ _).mp hp
    unfold z Dot.weight Hit.coeff
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _ _ _ h₂)).trans (hw _ _ _ h₁)
  have hs := ((hv.rows _).canSlide ht).expand
    (fun p hu => (hv.info _ p hu).toValid) (Dot.value F a a (k+1) X) z (fun _ _ _ _ => rfl)
  have hu := congrArg norm hs
  rw [norm_mul,Complex.norm_natCast] at hu
  rw [Hit.layerSum,hf.layer_eq (hv.rows _) ho (Nat.succ_pos k)
    (by have := s.fit.lowM;omega),hu]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hz _ hp)

theorem shifted (s : Site r J H X) (hv : Rows r f V)
    (hf : Hit.Family R H r.m₁ f) (ho : ∀ n r s, f n r s → r.Coprime 2)
    (hw : ∀ n r s,f n r s → ‖w n r s‖≤1)
    (F : Finset ℤ) (a : ℤ → ℂ) (o : ℝ) (S : Finset ℕ) :
    (J:ℝ)*(∑ k∈S,‖Hit.layerSum R F a X w (k+1)‖) ≤
      ∑ p∈pack S V,‖∑ j∈Ico (Dot.cutoff J H p.1) (Dot.cutoff J r.m₁ p.1),
        actual F a o (locX X) locZ (locW o) p j‖ := by
  rw [pack_sum,mul_sum]
  apply sum_le_sum
  intro k _
  refine (slide s hv hf ho hw F a k).trans_eq (sum_congr rfl fun p hp => ?_)
  unfold piece Dot.localSum
  exact congrArg norm (sum_congr rfl fun j _ =>
    (term_eq (hv.info _ _ hp).toValid s.pos o j F a).symm)

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {δ h b Z A : ℝ}

theorem geo (s : Site r J H X) (hn : 0<r.n₀) :
    Single.Geo r X r.span (Bal.amp r X 0) := by
  have hx := s.pos
  have ha := s.hi
  have hm := s.size
  have h₀ := r.rpos
  have h₁ := r.spos
  refine ⟨s.flat,hx,by unfold Ranges.span;positivity,hn,Bal.amp_lb _ _ hx,s.fit.low,s.fit.log,?_,?_,?_⟩
  · rw [←div_le_iff₀ hx,Bal.amp]
    apply le_add_of_le_of_nonneg _ (by unfold Ranges.span;positivity)
    exact le_add_of_nonneg_left (by positivity)
  · rw [←div_le_iff₀ (by unfold Ranges.lo;positivity : 0<(r.lo:ℝ)),Bal.amp]
    exact le_add_of_nonneg_left (by positivity)
  · rw [Ranges.span,div_mul_cancel₀ _ (by positivity)]

theorem near (g : Single.Geo r X Z A) (hp : r.InRow 0 p) (hq : r.InRow 0 q)
    (hh : 0<h) (hd : 0<δ) (hm : δ≤Z*h)
    (hpw : 0≤locW o p) (hqw : 0≤locW o q)
    (he : cell h δ (locX X) locZ (locW o) p = cell h δ (locX X) locZ (locW o) q) :
    Single.Close (Single.tolerance A h) p q := by
  simp only [cell,Arc.bin,plane,Prod.mk.injEq] at he
  have aux {a b h : ℝ} (ha : 0≤a) (hb : 0≤b) (hh : 0<h) (he : ix h a=ix h b) :
      |b-a|≤h := by
    have hi : a∈slot h (ix h a) := floor_mem ha hh
    rw [he] at hi
    exact slot_dist (floor_mem hb hh) hi
  have hz : |(q.chart X 0).z-(p.chart X 0).z|≤δ :=
    aux (g.z hp).1.le (g.z hq).1.le hd he.1.1
  have hx : |log (q.chart X 0).x-log (p.chart X 0).x|≤h :=
    aux (log_nonneg (g.x hp).1) (log_nonneg (g.x hq).1) hh he.1.2
  have hn := aux hpw hqw hh he.2
  have lo {w} (hw : Z≤A*w) : 1≤A/Z*w := by rw [div_mul_eq_mul_div,one_le_div g.zp];exact hw
  have hw := log_diff (g.z hq).1 (g.z hp).1 (lo (g.z hq).2.2) (lo (g.z hp).2.2)
    (hz.trans hm)
  rw [←mul_assoc,div_mul_cancel₀ _ g.zp.ne',Bal.flat_z hq.toValid (g.unit.flat hq),
    Bal.flat_z hp.toValid (g.unit.flat hp)] at hw
  have pq := (g.x hq).1
  have pp := (g.x hp).1
  have ht := diff_log (zero_lt_one.trans_le pq) (zero_lt_one.trans_le pp)
    (g.x hq).2.2 (g.x hp).2.2 hx
  have h₀ := g.xp
  have hc := hq.toValid.place h₀ pq
  have hc' := hp.toValid.place h₀ pp
  have hg := log_diff (B:=3) (by linarith only [hc] : 0<(q.chart X 0).x+ -2/X)
    (by linarith only [hc'] : 0<(p.chart X 0).x+ -2/X) hc hc'
    (show |((q.chart X 0).x+ -2/X)-((p.chart X 0).x+ -2/X)|≤A*h by
      rwa [add_sub_add_right_eq_sub])
  rw [hq.toValid.logC h₀,hp.toValid.logC h₀,(g.unit.flat hq).1,(g.unit.flat hp).1,
    Nat.cast_one,log_one] at hg
  rw [hq.toValid.logX h₀,hp.toValid.logX h₀] at hx
  have hp₀ := hp.n
  have hq₀ := hq.n
  have hp₁ := hp.r
  have hq₁ := hq.r
  unfold locW at hn
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)] at hn
  have ha := le_mul_of_one_le_left hh.le g.amp
  simp only [abs_le] at hw hg hn hx
  refine ⟨?_,?_,?_,?_⟩ <;> rw [Single.tolerance,abs_le] <;> constructor <;>
    linarith only [hw,hg,hn,hx,ha,hh]

theorem bounds (hc : Single.Close (Single.tolerance A h) p q) (hb : Single.tolerance A h ≤ b)
    (hp : r.InRow 0 p) (hq : r.InRow 0 q) : Bal.Bounds r b p q := by
  exact ⟨Bal.discrete hq.n hp.n (mem_Icc.mp hq.nIn).2 (mem_Icc.mp hp.nIn).2 (hc.n.trans hb) (Bal.up_width ..),
    Bal.discrete hq.r hp.r (mem_Icc.mp hq.rIn).2 (mem_Icc.mp hp.rIn).2 (hc.r.trans hb) (Bal.up_width ..),
    Bal.discrete hq.toValid.pc hp.toValid.pc (Bal.cbound hq) (Bal.cbound hp) (hc.c.trans hb) (Bal.up_width ..),
    Bal.discrete hq.m hp.m (mem_Ioc.mp hq.mIn).2 (mem_Ioc.mp hp.mIn).2 (hc.m.trans hb) (Bal.up_width ..)⟩

end Edge

end ChenMoving.Mellin.Back
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin.Back

open Filter Topology Real
namespace Edge
open ChenMoving.Mellin.Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
open Bal
variable {δ h B Z A : ℝ}

theorem pair_bound {V : Finset Dot} (g : Single.Geo r X Z A) (hv : ∀ p∈V,r.InRow 0 p)
    (hh : 0<h) (hd : 0<δ) (hm : δ≤Z*h) (hw : ∀ p∈V,0≤locW o p)
    (hb : Single.tolerance A h ≤ B) (ht : Thin r B) :
    (pairs V (cell h δ (locX X) locZ (locW o))).card≤V.card+Bal.cost r B := by
  let W := pairs V (cell h δ (locX X) locZ (locW o))
  let f : Dot × Dot → Mat × Mat := fun p => (mat p.1,mat p.2)
  have hi : Set.InjOn mat (↑V : Set Dot) :=
    fun p h q hq he => mat_inj (g.unit.flat (hv p h)) (g.unit.flat (hv q hq)) he
  have hj : Set.InjOn f (↑W : Set (Dot × Dot)) := by
    intro p h q g he
    exact Prod.ext (hi (mem_pairs.mp h).1 (mem_pairs.mp g).1 (congrArg Prod.fst he))
      (hi (mem_pairs.mp h).2.1 (mem_pairs.mp g).2.1 (congrArg Prod.snd he))
  change W.card≤_
  rw [←card_image_of_injOn hj,←card_image_of_injOn hi]
  have b (p) (hw₀ : p∈W) : Bounds r (B) p.1 p.2 := by
    obtain ⟨l,t,e⟩ := mem_pairs.mp hw₀
    exact Edge.bounds (Edge.near g (hv _ l) (hv _ t) hh hd hm (hw _ l) (hw _ t) e) hb (hv _ l) (hv _ t)
  refine Mat.box_energy (by norm_num) ht.upper (tau_bound _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    obtain ⟨l,t,_⟩ := mem_pairs.mp h
    exact mem_product.mpr ⟨mem_image_of_mem _ l,mem_image_of_mem _ t⟩
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact determinant (hv _ h).toValid (g.unit.flat (hv _ h))
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    simpa [mat] using (mem_Icc.mp (hv _ h).nIn).2
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact ht.away (hv _ h)
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact (b p h).rows
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact (b p h).lab (hv _ (mem_pairs.mp h).1)
  · intro p hu
    obtain ⟨p,h,rfl⟩ := mem_image.mp hu
    exact (b p h).det


end Edge

end ChenMoving.Mellin.Back
end
end
