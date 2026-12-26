import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup021

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeDivisors
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}

def mult (r : Ranges) := tau (2*r.y+2)*tau (2*r.y+2)

theorem div_count {n : Dot → ℕ} (s : Site r J H X)
    (hu : ∀ p∈U,r.InRow k p) (hj : j≤J)
    (hn : ∀ p∈U,0<n p ∧ n p≤r.n₁)
    (hi : ∀ p∈U,∀ q∈U,p.r=q.r → n p=n q → p.n=q.n)
    (hd : ∀ p∈U,p.r∣(p.shift j).m*n p+2) (x : ℕ) :
    (U.filter (fun p => (p.shift j).m*n p=x)).card ≤ mult r := by
  by_cases ht : x≤2*r.y
  · apply le_trans _ (Nat.mul_le_mul (tau_bound (2*r.y+2) x (by omega))
      (tau_bound (2*r.y+2) (x+2) (by omega)))
    rw [←card_product]
    apply card_le_card_of_injOn (fun p : Dot => (n p,p.r))
    · intro p hp
      obtain ⟨h,rfl⟩ := mem_filter.mp hp
      have hw := Nat.mul_pos ((hu _ h).toValid.shift j).m (hn _ h).1
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,hw.ne'⟩,
        Nat.mem_divisors.mpr ⟨hd p h,by omega⟩⟩
    · intro p hp q hq he
      obtain ⟨hp,h₁⟩ := mem_filter.mp hp
      obtain ⟨hq,h₂⟩ := mem_filter.mp hq
      obtain ⟨he,hr⟩ := Prod.mk.inj he
      have hm : (p.shift j).m=(q.shift j).m :=
        Nat.eq_of_mul_eq_mul_right (hn _ hq).1 (by rw [←h₂,←he] at h₁;rw [←he];exact h₁)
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
  div_count (n:=Dot.n) s hu hj (fun _ hp => ⟨(hu _ hp).n,(mem_Icc.mp (hu _ hp).nIn).2⟩)
    (fun _ _ _ _ _ he => he) (fun p hp => dvd_trans (dvd_mul_right ..)
      ((hu p hp).toValid.shift j).left) x

theorem rcount (s : Site r J H X) (hu : ∀ p∈U,r.InRow (k+1) p) (hj : j≤J) (x : ℕ) :
    (U.filter (fun p => rval j k p=x)).card≤ mult r :=
  div_count (n:=Dot.v (k+1)) s hu hj
    (fun _ hp => ⟨(hu _ hp).toValid.pv,(mem_Icc.mp (hu _ hp).vIn).2⟩)
    (fun _ _ _ _ h he => by simp [Dot.v,h] at he;exact he)
    (fun p hp => dvd_trans (dvd_mul_right ..) ((hu p hp).toValid.shift j).right) x

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeBundle
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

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
    ⟨hv.m,hv.n,hv.r,hv.s,hv.t,hv.left,?_⟩⟩,hk⟩
  · simpa [h₁,h₂] using hf
  · simpa [Dot.v,h₁,h₂] using hv.left

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeMoved
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeShift
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeNear
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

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
  have hc : 0≤2/X := by positivity
  have hg := log_diff (B:=1) (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le pq) hc)
    (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le pp) hc) (by linarith only [pq,hc])
    (by linarith only [pp,hc]) (show |((q.chart X 0).x+2/X)-((p.chart X 0).x+2/X)|≤A*h by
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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeEnergy
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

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

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgePlan
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}
variable {R : Finset Hit} {w : ℕ → ℕ → ℕ → ℂ}
variable {N K T Q Q' l : ℕ} {δ h A P E E' b L : ℝ}

def innerL (r : Ranges) := 1/r.span-1
def innerB (r : Ranges) (J : ℕ) (X : ℝ) := 2*Bal.amp r X 0/r.span + J
def meshWidth (r : Ranges) (X b : ℝ) := Single.tolerance (Bal.amp r X 0) b

structure Plan (r : Ranges) (H J N K T Q Q' l : ℕ)
    (X L h δ b E E' : ℝ) : Prop extends Site r J H X where
  npos : 0<r.n₀
  xpos : 1<X
  nbound : (r.n₁:ℝ)≤X
  rbound : ((r.r₁*(r.stepK+1):ℕ):ℝ)≤X
  Jpos : 0<J
  Kpos : 0<K
  Tpos : 0<T
  Llarge : log X≤L
  Lgrid : L*Arc.step K=h
  hpos : 0<h
  hgrid : h*N=2*π
  halign : h≤log 2
  hband : h≤b
  dpos : 0<δ
  dgrid : δ*N=r.span
  small : δ≤r.span/(2*Bal.amp r X 0)
  sp : r.span<1
  Tbig : 2*r.n₁≤T*r.r₀*(l+1)
  Thin : Bal.Thin r (meshWidth r X b)
  inPos : 0≤E
  outPos : 0≤E'
  inWave : ∀ m : ℤ,(Q:ℤ)< |m| → b*|(m:ℝ)|≤2 →
    Van.Estimate (innerL r) (innerB r J X) (|(m:ℝ)|/(2*π)) E
  outWave : Arc.good Q' K (Ioc l r.stepK) (bandShift L) E'

def sites (r : Ranges) := r.y*(tau (r.y+2))^4
def density (r : Ranges) (X b : ℝ) := sites r + Bal.cost r (meshWidth r X b)

variable (s : Plan r H J N K T Q Q' l X L h δ b E E')
namespace Plan
include s

theorem lpos : 0<L := (log_pos s.xpos).trans_le s.Llarge

theorem geometry : Single.Geo r X r.span (Bal.amp r X 0) := geo s.toSite s.npos

theorem config (ha : Budget F A P a) (hb : band F b) : Setting F a J N h δ r.span A P := by
  have hp := s.size
  refine ⟨s.hpos,s.hgrid,s.dpos,s.dgrid,?_,coarsen hb s.hband,ha⟩
  rw [Ranges.span,div_mul_eq_mul_div,div_le_one (by positivity : (0:ℝ)<r.m₀)]
  exact_mod_cast s.short

theorem rangeWide : 2*log X<h*(4*K:ℕ) := by
  have hp := s.Kpos
  have he : h*(4*K:ℕ)=L*(2*π) := by
    rw [←s.Lgrid,Arc.step];push_cast;field_simp
  rw [he,mul_comm (2:ℝ)]
  exact (mul_le_mul_of_nonneg_right s.Llarge (by norm_num : (0:ℝ)≤2)).trans_lt
    (mul_lt_mul_of_pos_left (by linarith [pi_gt_three]) s.lpos)

end Plan

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeFrame
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge
open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}
variable {R : Finset Hit} {w : ℕ → ℕ → ℕ → ℂ}
variable {N K T Q Q' l : ℕ} {δ h A P E E' b L : ℝ}
variable (s : Plan r H J N K T Q Q' l X L h δ b E E')
namespace Plan
include s

theorem wp (hp : r.InRow 0 p) : 0≤locW (log X) p := by
  have hx := s.pos
  have hn := hp.n
  have hr := hp.r
  rw [locW,←log_mul hx.ne' (by positivity),←mul_div_assoc]
  apply log_nonneg
  rw [one_le_div (by positivity)]
  have hl : (p.n:ℝ) ≤ X := (Nat.cast_le.mpr (mem_Icc.mp hp.nIn).2).trans s.nbound
  exact hl.trans (le_mul_of_one_le_right hx.le (by exact_mod_cast hr))

theorem wide (hp : r.InRow 0 p) (hk : k≤r.stepK) :
    bump (locW (log X) p) k<h*(4*K:ℕ) := by
  apply lt_of_le_of_lt _ s.rangeWide
  have hn := hp.n
  have hr := hp.r
  rw [bump,locW,two_mul,add_assoc,←log_mul (by positivity) (by positivity)]
  apply add_le_add le_rfl
  apply log_le_log (by positivity)
  rw [div_mul_eq_mul_div]
  refine (div_le_self (by positivity) (show 1≤(p.n:ℝ) by exact_mod_cast hn)).trans ?_
  exact le_trans (by exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hp.rIn).2 (Nat.succ_le_succ hk))
    s.rbound

theorem lower (hp : r.InRow 0 p) (hk : l<k) :
    log X-log T+h≤bump (locW (log X) p) k := by
  have ht := s.Tpos
  have hn := hp.n
  have hr := hp.r
  have hc : 2*p.n≤T*p.r*(k+1) :=
    (Nat.mul_le_mul_left _ (mem_Icc.mp hp.nIn).2).trans (s.Tbig.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (mem_Icc.mp hp.rIn).1) (Nat.succ_le_succ hk.le)))
  have hm : log 2≤ log T + (log ((p.r:ℝ)/p.n)+log (k+1:ℕ)) := by
    rw [←log_mul (by positivity) (by positivity),←log_mul (by positivity) (by positivity)]
    apply log_le_log (by norm_num)
    rw [div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ (by positivity),←mul_assoc]
    exact_mod_cast hc
  unfold bump locW
  linarith only [hm,s.halign]

theorem frame (hu : ∀ p∈U,r.InRow 0 p) :
    Frame U (Ioc l r.stepK) (locX X) locZ (locW (log X)) N K T h δ (log X) L := by
  refine ⟨s.Kpos,s.Tpos,s.lpos,s.Lgrid,?_,?_,fun p hp => (s.toSite.loc (hu p hp)).1,
    fun p hp => s.wp (hu p hp),?_,fun p hp k hk => s.lower (hu p hp) (mem_Ioc.mp hk).1⟩
  · intro p hp
    have hz := s.geometry.z (hu p hp)
    have hx := s.toSite.loc (hu p hp)
    exact mem_product.mpr ⟨floor_range hz.1.le s.dpos (hz.2.1.trans_eq s.dgrid.symm),
      floor_range hx.1 s.hpos (hx.2.trans_eq s.hgrid.symm)⟩
  · intro p hp
    refine floor_range (s.wp (hu p hp)) s.hpos ?_
    simpa [bump] using s.wide (hu p hp) (Nat.zero_le r.stepK)
  · intro p hp k hk
    have hw := s.wp (hu p hp)
    exact floor_range (add_nonneg hw (log_nonneg (by exact_mod_cast Nat.succ_pos k)))
      s.hpos (s.wide (hu p hp) (mem_Ioc.mp hk).2)

end Plan
end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeSparse
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge
open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}
variable {R : Finset Hit} {w : ℕ → ℕ → ℕ → ℂ}
variable {N K T Q Q' l : ℕ} {δ h A P E E' b L : ℝ}
variable (s : Plan r H J N K T Q Q' l X L h δ b E E')
namespace Plan
include s

theorem zrange (hp : r.InRow 0 p) :
    r.span/(2*Bal.amp r X 0)≤δ*ix δ (locZ p) ∧ δ*ix δ (locZ p)<r.span := by
  obtain ⟨ha,hb,hc⟩ := s.geometry.z hp
  change 0<locZ p at ha
  have hm : locZ p∈slot δ (ix δ (locZ p)) := floor_mem ha.le s.dpos
  refine ⟨?_,hm.1.trans_lt hb⟩
  have ht := hm.2
  push_cast at ht
  have h₀ : 0<Bal.amp r X 0 := zero_lt_one.trans_le s.geometry.amp
  have he : 2*(r.span/(2*Bal.amp r X 0))≤locZ p := by
    rw [←mul_div_assoc,show 2*r.span/(2*Bal.amp r X 0) = r.span/Bal.amp r X 0 by field_simp]
    exact (div_le_iff₀ h₀).mpr (by rw [mul_comm];exact hc)
  linarith only [he,s.small,ht]

theorem inner (hp : r.InRow 0 p) (hb : band F b) :
    Gram.Sparse F Q J (move (δ*ix δ (locZ p))) E := by
  let z : ℝ := δ*ix δ (locZ p)
  obtain ⟨hz,hz'⟩ := s.zrange hp
  have hA := zero_lt_one.trans_le s.geometry.amp
  have hZ := s.geometry.zp
  have hp : 0<z := lt_of_lt_of_le (by positivity) hz
  have h₀ : innerL r≤1/z-1 := sub_le_sub_right
    (one_div_le_one_div_of_le hp hz'.le) _
  have h₁ : 1/z-1+J≤ innerB r J X := by
    have ht := one_div_le_one_div_of_le (by positivity : 0<r.span/(2*Bal.amp r X 0)) hz
    rw [one_div,one_div,inv_div] at ht
    unfold innerB
    rw [one_div]
    exact add_le_add ((sub_le_self _ zero_le_one).trans ht) le_rfl
  refine Gram.from_wave hp (hz'.trans s.sp) h₀ h₁ ?_
  intro m hm n hn h
  apply s.inWave _ h
  have hh := s.hpos.trans_le s.hband
  rw [Int.cast_sub]
  apply (mul_le_mul_of_nonneg_left (abs_sub ..) hh.le).trans
  rw [mul_add]
  linarith only [hb _ hm,hb _ hn]

theorem pair (hu : ∀ p∈U,r.InRow 0 p) (hs : U.card ≤ sites r) :
    (pairs U (cell h δ (locX X) locZ (locW (log X)))).card≤density r X b := by
  have ha := zero_lt_one.trans_le s.geometry.amp
  have hb : Single.tolerance (Bal.amp r X 0) h≤ meshWidth r X b := by
    unfold meshWidth Single.tolerance
    gcongr
    exact s.hband
  exact (pair_bound s.geometry hu s.hpos s.dpos (mesh s.hgrid s.dpos s.dgrid)
    (fun p hp => s.wp (hu p hp)) hb s.Thin).trans (Nat.add_le_add hs le_rfl)

end Plan
end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeLayers
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}
variable {R : Finset Hit} {w : ℕ → ℕ → ℕ → ℂ}
variable {N K T Q Q' l : ℕ} {δ h A P E E' b L : ℝ}

def baseTrace (r : Ranges) (J N : ℕ) (h A : ℝ) := (J:ℝ)*tax (2*r.y) (mult r) N h A
def shiftedLoss (r : Ranges) (J N : ℕ) (S : Finset ℕ) (h b A : ℝ) :=
  (J:ℝ)*loss (2*r.y) (mult r*S.card) N h b A

def charges (r : Ranges) (N K T Q Q' J : ℕ) (S : Finset ℕ)
    (X h δ b A P E E' : ℝ) :=
  (budget N K T Q Q' J S h δ r.span A P E E' (density r X b) (sites r)
    (baseTrace r J N h A) + shiftedLoss r J N S h b A)/J

variable (s : Plan r H J N K T Q Q' l X L h δ b E E')
namespace Plan
include s

theorem model (hv : Rows r f V) (ho : ∀ n r s, f n r s → r.Coprime 2)
    (ha : Budget F A P a) (hb : band F b) :
    Model F a (V 0) (Ioc l r.stepK) (locX X) locZ (locW (log X)) J N K T Q Q'
      h δ (log X) L r.span A P E E' (density r X b) (sites r) (baseTrace r J N h A) := by
  have hc : (V 0).card ≤ sites r := Ranges.count (hv.info 0)
    (fun p hp => ho _ _ _ ((hv.rows 0 p).mp hp).1.1) (tau_bound _)
  exact ⟨s.frame (hv.info 0), s.config ha hb,s.Jpos,s.outWave,s.outPos,s.inPos,
    fun _ hp => s.inner (hv.info _ _ hp) hb,
    Nat.cast_le.mpr (s.pair (hv.info 0) hc),Nat.cast_le.mpr hc,
    trace_bound (s.config ha hb) (fun _ hp => (s.toSite.loc (hv.info 0 _ hp)).1)
      (fun _ hp => (s.geometry.z (hv.info 0 _ hp)).1.le)
      (s.toSite.trace_cloud (hv.info 0))⟩

theorem layers (hen : r.Encloses f) (hf : Hit.Family R H r.m₁ f)
    (ho : ∀ n r s, f n r s → r.Coprime 2) (ht : H≤r.m₁)
    (hw : ∀ n r s,f n r s → ‖w n r s‖≤1)
    (ha : Budget F A P a) (hb : band F b) :
    (∑ k∈Ioc l r.stepK,‖Hit.layerSum R F a X w (k+1)‖) ≤
      charges r N K T Q Q' J (Ioc l r.stepK) X h δ b A P E E' := by
  choose V hv hr using hen.rows
  have hu : Rows r f V := ⟨hv,hr⟩
  let S := Ioc l r.stepK
  have he := (s.model hu ho ha hb).reduce (hu.sub s.flat S)
    (fun _ hp => (s.geometry.z (hr 0 _ hp)).1.le) (s.toSite.clouds hu S (log X))
    hb s.hband (l:=fun p => Dot.cutoff J H p.1) (r:=fun p => Dot.cutoff J r.m₁ p.1)
    (fun _ _ => Dot.cutoff_mono ht _ _) (fun _ _ => Dot.cutoff_le ..)
  have hj := s.Jpos
  rw [charges,le_div_iff₀ (by positivity : (0:ℝ)<J),mul_comm]
  exact (shifted s.toSite hu hf ho hw F a (log X) S).trans he

end Plan

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeBill
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

open ChenMoving.Box Hit

theorem split {K l : ℕ} {B E : ℝ} (f : ℕ → ℂ)
    (hs : ∀ k,‖f k‖≤B) (hl : (∑ k∈Ioc l K,‖f (k+1)‖)≤E) :
    ‖∑ k∈Icc 1 K,f k‖ ≤ ((l+1:ℕ):ℝ)*B + E := by
  have he : ∑ k∈Icc 1 K,f k = ∑ k∈range K,f (k+1) := by
    refine sum_bij' (fun k _ => k-1) (fun k _ => k+1) ?_ ?_ ?_ ?_ ?_
    all_goals intro k hk; simp only [mem_range,mem_Icc] at *;first | omega | rw [Nat.sub_add_cancel hk.1]
  rw [he]
  apply (norm_sum_le ..).trans
  have h₁ : range K ⊆ range (l+1) ∪ Ioc l K := by
    intro k hk;simp only [mem_range,mem_union,mem_Ioc] at *;omega
  have hd : Disjoint (range (l+1)) (Ioc l K) := by
    apply disjoint_left.mpr; intro k hk h';simp only [mem_range,mem_Ioc] at *;omega
  apply le_trans (sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => norm_nonneg _))
  rw [sum_union hd]
  exact add_le_add ((sum_le_sum fun k _ => hs _).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])) hl

def bill (r : Ranges) (l : ℕ) (A E : ℝ) :=
  let B := (tau (r.y+2):ℝ)^3*(3*((10*r.y:ℕ):ℝ)*A)
  (tau (r.y+2):ℝ)*B+2*(((l+1:ℕ):ℝ)*B+E)

theorem estimate {U : Finset Hit} {r : Ranges} {H L : ℕ}
    {f : ℕ → ℕ → ℕ → Prop} {F : Finset ℤ} {a : ℤ → ℂ} {X A E : ℝ}
    {w : ℕ → ℕ → ℕ → ℂ} {u : ℕ×ℕ → ℂ}
    (h : Family U H r.m₁ f) (hb : r.Encloses f) (hr : Bal.Unit r)
    (hw : ∀ p∈U,‖w p.n p.r p.s‖≤1) (hu : ∀ y∈r.outer H,‖u y‖≤1)
    (hp : Positioned (U.image Hit.prod) X r.y)
    (ha : bulk F a X U≤3*((10*r.y:ℕ):ℝ)*A)
    (hl : (∑ k∈Ioc L r.stepK,‖layerSum U F a X w (k+1)‖) ≤ E) :
    ‖Hit.total U F a X w u‖^2 ≤ ((r.outer H).card:ℝ)*bill r L A E := by
  have hg (p) (h' : p∈U) := h.good h'
  have hd := tau_bound (r.y+2)
  have hx (p) (hp' : p∈U) := (hp _ (mem_image_of_mem Hit.prod hp')).2.1
  have ho (p) (hp : p∈U) := (hb.bounds h hp).1
  have hK (p) (hp : p∈U) : p.n≤r.stepK*p.r := by
    have a := hb.bounds h hp
    exact (mem_Icc.mp a.2).2.trans (r.stepK_ok.trans (Nat.mul_le_mul_left _
      (mem_Icc.mp (mem_product.mp a.1).2).1))
  have hi := (inner_cost hg hx hd hw).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  apply (bilinear (g:=Hit.n) ho (inner F a X w) u hu
    (diag_count hg (fun p hp => Nat.add_le_add_right (hx p hp) 2) hd)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) ?_
  rw [h.off_eq hK]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact split (layerSum U F a X w)
    (fun k => (Bal.layer_small hr h hb k _).trans hi) hl

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeSave
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge
open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}
variable {V : ℕ → Finset Dot} {f : ℕ → ℕ → ℕ → Prop}
variable {R : Finset Hit} {w : ℕ → ℕ → ℕ → ℂ}
variable {N K T Q Q' l : ℕ} {δ h A P E E' b L : ℝ}
variable (s : Plan r H J N K T Q Q' l X L h δ b E E')
namespace Plan
include s

theorem save {ξ : ℝ} (hy : 0<r.y) (hb : 0<fine r) (hfb : fine r ≤ b)
    (htax : ((r.outer H).card:ℝ)*bill r l A
      (charges r N K T Q Q' J (Ioc l r.stepK) X h δ b A P E E') ≤ (X^(1-ξ/4))^2) :
    Saving r H X b A P ξ := by
  intro U F a w z f hen hf ho ht hw hz hw' ha
  have hx := s.pos
  have hlo := s.fit.lowM
  have hl : X ≤ ((H*r.n₀:ℕ):ℝ) := s.fit.low.trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega)))
  have hj : fine r*((10*r.y:ℕ):ℝ)=2*π := div_mul_cancel₀ _ (by positivity)
  have hp := hen.locate hf hl hx s.fit.log
  have ha' := coarsen hw' hfb
  have hd' : Hit.bulk F a X U ≤ 3*((10*r.y:ℕ):ℝ)*A :=
    (hp.cost hx hb hj (fine_size hy) ha' a).trans
      (mul_le_mul_of_nonneg_left ha.l2 (by positivity))
  have hi := estimate hf hen s.flat (fun p h => hw _ _ _ ((hf p).mp h).1) hz
    hp hd' (s.layers hen hf ho ht hw ha hw')
  exact le_of_sq_le_sq (hi.trans htax) (by positivity)

end Plan
end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgePrices
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges}
  {J N K T Q Q' H l D Y : ι → ℕ} {S : ι → Finset ℕ}
  {X h A P δ b L E E' Z C M R : ι → ℝ} {c d u f q t e e' ξ : ℝ}

theorem high_rate (hj : Count s J c) (ht : Count s T t)
    (hz : Rate s Z (-c)) (hd : Rate s δ (-c-f)) (hh : Rate s h (-f))
    (ha : Rate s A 0) (hp : Rate s P (-u)) (hu : c≤2*u) (ht' : 0<t) :
    Rate s (fun i => highPrice (T i) (J i) (δ i) (h i) (Z i) (A i) (P i))
      (t+c+3*f) := by
  have hm := singleton_cost hj hz ha hp
  rw [min_eq_left hu] at hm
  have hc : Rate s (fun i => cost (range (J i)) (J i) (Z i) (A i) (P i)) 0 := by
    refine ((hm.mul hj.rate).adjust (neg_add_cancel c)).congr ?_
    exact Eventually.of_forall fun i => by
      simp only [cost,card_singleton,card_range,Nat.cast_one];ring
  have hv := (ht.rate.add (s.fixed (by norm_num : (0:ℝ)<2))).adjust (max_eq_left ht'.le)
  have hw := (hc.smul (show (0:ℝ)<54 by norm_num)).div (hd.mul (hh.pow 2))
  exact (hv.mul hw).adjust (by push_cast;ring)

theorem low_rate (hj : Count s J c) (hn : Count s N f) (ht : Count s T t)
    (hq : Count s Q u) (ha : Rate s A 0) (hp : Rate s P (-u)) (he : Rate s E (c-e))
    (hu : 0<u) (ht' : 0<t) :
    Rate s (fun i => lowPrice (T i) (N i) (Q i) (J i) (A i) (P i) (E i))
      (t+f+c-min u e) := by
  have hy := ((hq.rate.smul (by norm_num : (0:ℝ)<2)).add (s.fixed zero_lt_one)).adjust
    (max_eq_left hu.le)
  have hg := ((hj.rate.mul (hy.mul (hp.pow 2))).add (he.mul ha)).adjust
    (show max (c+(u+(2:ℕ)*(-u))) (c-e+0) = c-min u e by
      rw [min_def,max_def];push_cast;split_ifs <;> linarith)
  have hv := (ht.rate.add (s.fixed (by norm_num : (0:ℝ)<2))).adjust (max_eq_left ht'.le)
  exact (hv.mul ((hn.rate.smul (by norm_num : (0:ℝ)<3)).mul hg)).adjust (by ring)

end Edge

end ChenMoving.Mellin
end
end
