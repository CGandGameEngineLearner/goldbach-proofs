import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup039

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TypeOne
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

theorem Form.apply {M : ι → ℕ} {v : ι → ℝ}
    (hr : Form s r b d) (hn : Count s M (1/3)) (hv : Rate s v (-(1/3)))
    (hloc : ∀ᶠ i in s.l,(r i).Positioned (H i) (s.X i))
    (hm : ∀ᶠ i in s.l,v i*M i=2*π) (hh : ∀ᶠ i in s.l,v i ≤ h i)
    (hp : Rate s P (-u)) (he : Rate s E (1-e)) (he' : 0<e) (hu : e<u)
    (hc : ∀ᶠ i in s.l,(r i).span≤v i ∨
      Fee (r i) (M i) (power (s.X i) (r i)) (v i) (A i) (E i)) :
    ∀ᶠ i in s.l,Saving (r i) (H i) (s.X i) (h i) (A i) (P i) (s.X i^(1-e/2)) := by
  have hlo := (hr.low_rate hp hn).lt (hr.avg.mul he) (by linarith only [hu])
  have h₁ := (he.add he).lt (s.rpower (1-e/2)) (by rw [max_self];linarith)
  filter_upwards [hr.geometry hloc,hloc,hn.pos,hv.pos,hm,hr.hi.pos,
    hr.hi.le hr.m₀ (by linarith only [hr.high,hr.du]),hp.pos,hh,he.pos,hc,hlo,h₁]
    with i g hl hn hv hm ht hle hp hh he hc hlo h₁
  exact sieve g hl.lowM hn hv hm ht hle hp.le hh he.le hc hlo.le h₁.le

/-- Type I. The second variable is free, the divisor and the first variable can carry
arbitrary joint bounded weights. Any positive polynomial saving on the peak suffices. -/
theorem type_one (hr : Form s r b d) (hn : Count s N (1/3)) (hh : Rate s h (-(1/3)))
    (hloc : ∀ᶠ i in s.l,(r i).Positioned (H i) (s.X i))
    (hm : ∀ᶠ i in s.l,h i*N i=2*π) (ha : Rate s A 0) (hp : Rate s P (-u))
    (he : 0<e) (hu : e<u) (hx : e<1/2-max b d) :
    ∀ᶠ i in s.l,Saving (r i) (H i) (s.X i) (h i) (A i) (P i) (s.X i^(1-e/2)) := by
  rcases lt_or_ge (b+d) (2/3) with hbd|hbd
  · exact hr.apply hn hh hloc hm (Eventually.of_forall fun _ => le_rfl) hp
      (s.rpower _) he hu ((hr.span.lt hh (by linarith only [hbd])).mono
        (fun _ h => Or.inl h.le))
  have h₁ := hr.pad_rate hr.cell_rate hn hbd
  have h₂ := hr.rate_mesh hn hbd
  apply hr.apply h₁ h₂ hloc _ _ hp (s.rpower _) he hu
    ((hr.high_work hn hbd ha (s.rpower _) hx).mono fun _ h => Or.inr h)
  · filter_upwards [h₁.pos] with i hi
    exact div_mul_cancel₀ _ (Nat.cast_pos.mpr hi).ne'
  · filter_upwards [hm,hn.pos,hh.pos] with i he hn h
    rw [mesh,div_le_iff₀ (by unfold pad; positivity),←he]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right ..)) h.le

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.StrideCut
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
namespace Stride
open Dot

variable {U : Finset Dot} {r : Ranges} {H N J B j e k : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : Dot → ℂ} {E M : ℝ}

def big (e : ℕ) (p : Dot) := {p with t:=p.t*e}
def endAt (e J M : ℕ) (p : Dot) := cutoff J M (big e p)

theorem end_le (e J M : ℕ) (p : Dot) : endAt e J M p ≤ J := cutoff_le ..
theorem end_mono (ht : H≤B) (e J : ℕ) (p : Dot) : endAt e J H p ≤ endAt e J B p :=
  cutoff_mono ht J _

theorem end_iff (hp : Valid k p) (he : 0<e) (H : ℕ) (hj : j<J) :
    endAt e J H p ≤ j ↔ H<(p.shift (e*j)).m := by
  have h₀ : 0<(big e p).step := by
    rw [show (big e p).step=p.step*e by unfold big step; simp only; ring]
    exact Nat.mul_pos (step_pos hp) he
  rw [endAt,cutoff,min_le_iff,or_iff_right (not_le.mpr hj)]
  have hx : (p.shift (e*j)).m=(big e p).m+(big e p).step*j := by
    simp only [shift,big,step]
    ring
  rw [hx]
  split_ifs with hu
  · rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul h₀,mul_comm j]
    omega
  · omega

theorem end_pair (hp : Valid k p) (he : 0<e) (J H B j : ℕ) :
    j∈Ico (endAt e J H p) (endAt e J B p) ↔
      j∈range J ∧ H<(p.shift (e*j)).m ∧ (p.shift (e*j)).m≤B := by
  rw [mem_Ico,mem_range]
  by_cases hj : j<J
  · have hw := end_iff hp he H hj
    have ht := end_iff hp he B hj
    omega
  · have := end_le e J B p
    omega

theorem expand {M K : ℕ} (h : Slide U K M B) (he : 0<e) (hl : e*J≤K) (hp : ∀ p∈U,Valid k p)
    (f w : Dot → ℂ)
    (hw : ∀ p∈U,∀ j<J,w (p.shift (e*j))=w p) :
    (J:ℂ)*(∑ p∈mainRange U M,w p*f p) =
      ∑ p∈U,w p*(∑ j∈Ico (endAt e J M p) (endAt e J B p),f (p.shift (e*j))) := by
  have hs (j) (hj : j∈range J) :
      (∑ q∈mainRange U M,w q*f q) =
      ∑ p∈U, if j∈Ico (endAt e J M p) (endAt e J B p) then w p*f (p.shift (e*j)) else 0 := by
    rw [←h.image (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) he) hl),sum_image (shift_inj (e*j)).injOn,source,sum_filter]
    refine sum_congr rfl fun p hu => ?_
    simp only [end_pair (hp p hu) he,hw p hu j (mem_range.mp hj),and_iff_right hj]
  rw [←show (∑ _j∈range J, ∑ p∈mainRange U M,w p*f p) =
    (J:ℂ)*(∑ p∈mainRange U M,w p*f p) by simp]
  rw [sum_congr rfl hs,sum_comm]
  refine sum_congr rfl fun p hu => ?_
  rw [←sum_filter,mul_sum]
  have he : (range J).filter (fun j => j∈Ico (endAt e J M p) (endAt e J B p)) =
      Ico (endAt e J M p) (endAt e J B p) := by
    ext j
    rw [mem_filter,and_iff_right_of_imp]
    intro hj
    exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le (end_le ..))
  rw [he]


end Stride

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.StrideWindow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
namespace Stride
open Dot

variable {U : Finset Dot} {r : Ranges} {H N J B j e k : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : Dot → ℂ} {E M : ℝ}
def place (e : ℕ) (X : ℝ) (r : Ranges) (p : Dot) : Point :=
  ((e:ℝ)*(p.chart X 0).z,log (p.chart X 0).x,log (p.n/r.n₀:ℝ))

def amount (U : Finset Dot) (H : ℕ) (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ)
    (w : Dot → ℂ) :=
  ∑ p∈mainRange U H,w p*val F a X p

def Stable (e : ℕ) (w : Dot → ℂ) := ∀ p j,w (p.shift (e*j)) = w p

theorem inside (he : 0<e) (g : Geo r X Z A) (hp : r.InRow 0 p) :
    InBox ((e:ℝ)*Z) (place e X r p) := by
  obtain ⟨⟨a,b⟩,h⟩ := g.inside hp
  exact ⟨⟨mul_nonneg (Nat.cast_nonneg _) a,mul_lt_mul_of_pos_left b (Nat.cast_pos.mpr he)⟩,h⟩

theorem scaled (he : 0<e) (X δ h : ℝ) (r : Ranges) :
    (fun p => tile ((e:ℝ)*δ) h (place e X r p)) = pixel h δ X r := by
  funext p
  simp only [place,pixel,loc,tile,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr he.ne' : (e:ℝ)≠0)]

theorem slide_move (z : ℝ) (e j : ℕ) : move ((e:ℝ)*z) j=move z (e*j) := by
  unfold move
  rw [Nat.cast_mul]
  congr 2
  ring

theorem envelope {K : ℕ} (hx : 0<X) (hr : ∀ p∈U,r.InRow 0 p)
    (hs : Slide U K H r.m₁) (he : 0<e) (hl : e*J≤K) (ht : Stable e w)
    (hw : ∀ p∈U,‖w p‖≤1) (F : Finset ℤ) (a : ℤ → ℂ) :
    (J:ℝ)*‖amount U H F a X w‖ ≤ window U (fun p => block F a (place e X r p))
      (endAt e J H) (endAt e J r.m₁) := by
  have heq := expand hs he hl (fun p hu => (hr p hu).toValid)
    (val F a X) w (fun _ _ _ _ => ht _ _)
  have ho := congrArg (fun z : ℂ => ‖z‖) heq
  rw [norm_mul,Complex.norm_natCast] at ho
  rw [amount,ho]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun p hu => ?_))
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hw p hu)).trans_eq
  apply congrArg (fun z : ℂ => ‖z‖)
  apply sum_congr rfl
  intro j _
  simp only [val,test,block,place,chart,slide_move]
  rw [shifted_log hx (hr p hu).m (hr p hu).n]
  rfl

end Stride

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.StrideHigh
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
namespace Stride
open Dot

variable {U : Finset Dot} {r : Ranges} {H N J B j e k : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : Dot → ℂ} {E M : ℝ}


def depth (r : Ranges) (e : ℕ) := Nat.log 2 (2^r.depth/e)
def span (r : Ranges) (e : ℕ) := (e:ℝ)*r.span

structure Setup (U : Finset Dot) (r : Ranges) (e H : ℕ) (X A : ℝ) (w : Dot → ℂ) : Prop where
  g : Geo r X r.span A
  rows : ∀ p∈U,r.InRow 0 p
  ht : H≤r.m₁
  odd : ∀ p∈U,p.r.Coprime 2
  slide : Dot.Slide U (2^r.depth) H r.m₁
  stable : Stable e w
  unit : ∀ p∈U,‖w p‖≤1
  pos : 0<e
  fit : e*2^depth r e≤2^r.depth
  len : span r e*((2^depth r e:ℕ):ℝ)≤1

def Fee (r : Ranges) (e N : ℕ) (A h M E : ℝ) :=
  Thin r (tolerance A h) ∧ (volume r A h:ℝ)*
    totalPrice h (e*(r.span/N)) N (depth r e) M (span r e) ≤ ((2:ℝ)^depth r e*E)^2

theorem Setup.high_estimate (s : Setup U r e H X A w)
    (hn : 0<N) (hh : 0<h) (he : h*N=2*π)
    (hm : high F (span r e)) (ha : Budget F M P a) (hb : band F h)
    (hE : 0≤E) (hfee : Fee r e N A h M E) :
    ‖amount U H F a X w‖ ≤ E := by
  have hz := s.g.zp
  have hp := s.pos
  have hd := div_pos hz (Nat.cast_pos.mpr hn)
  have hd' := div_mul_cancel₀ r.span (by positivity : (N:ℝ)≠0)
  have hen := (energy s.rows s.g hh he hd hd' hfee.1).trans
    (Nat.add_le_add (Ranges.count s.rows s.odd (tau_bound _)) le_rfl)
  have hh' : e*(r.span/N)*N=span r e := by rw [mul_assoc,hd',span]
  have hδ : 0<e*(r.span/N) := by positivity
  have hi (p) (hu : p∈U) := inside hp s.g (s.rows p hu)
  have hZ : 0≤ span r e := by unfold span;positivity
  have ht' : 0≤price h (e*(r.span/N)) N (2^depth r e) M (span r e) := by
    unfold price
    have := amount_nn (2^depth r e) hZ
    have := (show 0≤ mass F a by unfold mass; positivity).trans ha.l2
    positivity
  have hwin := window_bound ht' (sample U (place e X r) hδ hh' hh he hi s.len hm ha hb)
    (endAt e (2^depth r e) H) (endAt e (2^depth r e) r.m₁)
    (fun p _ => end_mono s.ht _ _ p) (fun p _ => end_le ..)
  have heq := envelope s.g.xp s.rows s.slide hp s.fit s.stable s.unit F a
  push_cast at heq
  rw [scaled hp,mul_assoc,mul_assoc] at hwin
  have hi := (pow_le_pow_left₀ (by positivity) heq 2).trans
    (hwin.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hen)
      (show 0≤totalPrice h (e*(r.span/N)) N (depth r e) M (span r e) by
        unfold totalPrice;positivity)))
  apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^depth r e by positivity)
  exact le_of_sq_le_sq (hi.trans hfee.2) (by positivity)

end Stride

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.StrideLow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
namespace Stride
open Dot

variable {U : Finset Dot} {r : Ranges} {H N J B j e k : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : Dot → ℂ} {E M : ℝ}
theorem Setup.low_estimate (s : Setup U r e H X A w)
    (hh : 0<h) (he : h*N=2*π)
    (ha : Budget F M P a) (hp' : 0≤P) (hb : band F h) (hl : band F (span r e)) :
    (2:ℝ)^depth r e*‖amount U H F a X w‖≤lowPrice r A P N := by
  have hp := s.pos
  have h₁ := envelope s.g.xp s.rows s.slide hp s.fit s.stable s.unit F a
  push_cast at h₁
  have hz := s.g.zp
  have h₀ := zero_lt_one.trans_le s.g.amp
  apply h₁.trans
  rw [lowPrice,le_div_iff₀ hz,mul_comm,window,mul_sum]
  have hn : 0≤totalToll N := by unfold totalToll harmonic; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Ranges.count s.rows s.odd (tau_bound _))) (by positivity))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p hu
  obtain ⟨hz',hs',hlo⟩ := s.g.z (s.rows p hu)
  have hcut := (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (end_le e (2^depth r e) r.m₁ p))
    (show 0≤ span r e by unfold span; positivity)).trans s.len
  have hlo' := le_mul_of_one_le_left hz'.le (Nat.one_le_cast.mpr hp : (1:ℝ)≤e)
  have hs : e*(p.chart X 0).z ≤ span r e := mul_le_mul_of_nonneg_left hs'.le (Nat.cast_nonneg _)
  have hr' := (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans hcut
  apply (mul_le_mul_of_nonneg_right (hlo.trans (mul_le_mul_of_nonneg_left hlo' h₀.le))
    (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (low_block (l:=endAt e (2^depth r e) H p) (log (p.chart X 0).x)
      (hz'.trans_le hlo') hr' hh he ha hp' hb (fun m h => (mul_le_mul_of_nonneg_right
        hs (abs_nonneg _)).trans (hl m h))) h₀.le

theorem Setup.finite (s : Setup U r e H X A w)
    (hn : 0<N) (hh : 0<h) (he : h*N=2*π)
    (ha : Budget F M P a) (hp' : 0≤P) (hb : band F h)
    (hE : 0≤E) (hc : span r e≤h ∨ Fee r e N A h M E)
    (hl : lowPrice r A P N≤(2:ℝ)^depth r e*E) :
    ‖amount U H F a X w‖≤E+E := by
  have low (G : Finset ℤ) (hG : G⊆F) (hv : band G (span r e)) :
      ‖amount U H G a X w‖≤E := by
    apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^depth r e by positivity)
    exact (s.low_estimate hh he (budget_mono ha hG) hp' (fun m h => hb m (hG h)) hv).trans hl
  rcases hc with hle|hfee
  · exact (low F (Subset.refl F) fun m h => (mul_le_mul_of_nonneg_right
      hle (abs_nonneg _)).trans (hb m h)).trans (le_add_of_nonneg_right hE)
  let Q := fun m : ℤ => span r e*|(m:ℝ)|≤1
  have hq : amount U H F a X w = amount U H (F.filter Q) a X w +
      amount U H (F.filter (fun m => ¬Q m)) a X w := by
    rw [amount,amount,amount,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [←mul_add]
    exact congrArg _ (sum_filter_add_sum_filter_not F Q _).symm
  rw [hq]
  apply le_trans (norm_add_le _ _)
  exact add_le_add (low _ (filter_subset Q F) (fun m h => (mem_filter.mp h).2))
    (s.high_estimate hn hh he (fun m h => (not_le.mp
      (show ¬span r e*|(m:ℝ)|≤1 from (mem_filter.mp h).2)).le)
      (budget_mono ha (filter_subset _ _)) (fun m h => hb _ (mem_filter.mp h).1) hE hfee)

end Stride

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.StrideSieve
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
namespace Stride
open Dot

variable {U : Finset Dot} {r : Ranges} {H N J B j e k : ℕ} {X Z h δ A P : ℝ}
  {p q : Dot} {F : Finset ℤ} {a : ℤ → ℂ} {w : Dot → ℂ} {E M : ℝ}
variable {f : ℕ → ℕ → ℕ → Prop} {V : Finset Hit}
def periodic (e : ℕ) (w : Hit → ℂ) :=
  ∀ m n r s j,w ⟨m+e*j,n,r,s⟩=w ⟨m,n,r,s⟩

def tally (U : Finset Hit) (F : Finset ℤ) (a : ℤ → ℂ) (X : ℝ) (w : Hit → ℂ) :=
  ∑ p∈U, w p * test F a X (p.m*p.n)

theorem total_eq (hf : Hit.Family V H r.m₁ f) (hrow : Dot.Rows U 0 r.m₀ r.m₁ (Hit.same 0 f))
    (hr : ∀ p∈U,r.InRow 0 p) (hu : Bal.Unit r) (hm : r.m₀≤H)
    (ho : ∀ n r s, f n r s → r.Coprime 2) (F : Finset ℤ) (a : ℤ → ℂ)
    (X : ℝ) (w : Hit → ℂ) :
    tally V F a X w=amount U H F a X (fun p => w (Ranges.proj p)) := by
  refine sum_bij' (fun p _ => dup p) (fun p _ => Ranges.proj p) ?_ ?_
    (fun _ _ => rfl) ?_ (fun p _ => rfl)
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


def Saving (r : Ranges) (e H : ℕ) (X h M P E : ℝ) :=
  ∀ (U : Finset Hit) (F : Finset ℤ) (a : ℤ → ℂ) (w : Hit → ℂ)
      (f : ℕ → ℕ → ℕ → Prop),
    r.Encloses f → Hit.Family U H r.m₁ f → (∀ n r s, f n r s → r.Coprime 2) →
    H≤r.m₁ → periodic e w → (∀ p : Hit, f p.n p.r p.s → ‖w p‖≤1) →
    band F h → Budget F M P a → ‖tally U F a X w‖ ≤ E

theorem sieve {b Y : ℝ} (g : Geo r X r.span A) (hloc : 2*r.m₀≤H)
    (hn : 0<N) (hh : 0<h) (he : h*N=2*π) (hp : 0<r.hi) (hm : r.hi≤r.m₀)
    (hp' : 0≤P) (hb : h≤b) (hE : 0≤E) (hc : span r e≤h ∨ Fee r e N A h M E)
    (hl : lowPrice r A P N≤(2:ℝ)^depth r e*E) (hy : E+E≤Y)
    (ho' : 0<e) (hfit : e≤2^r.depth) :
    Saving r e H X b M P Y := by
  intro U F a w f hen hf ho ht hj' hw hw' ha
  obtain ⟨V,hv,hr⟩ := hen.rows 0
  rw [total_eq hf hv hr g.unit (by omega) ho]
  have hj (p) (h : p∈V) : r.m₀+p.step*2^r.depth≤H := by
    have h₀ := (Nat.mul_le_mul_right _ (hr p h).rstep).trans (Ranges.shifts hp hm)
    omega
  have h₁ : e*2^depth r e≤2^r.depth := by
    rw [mul_comm,←Nat.le_div_iff_mul_le ho']
    exact Nat.pow_log_le_self 2 (Nat.div_pos hfit ho').ne'
  have h₂ : span r e*((2^depth r e:ℕ):ℝ)≤1 := by
    unfold span
    rw [mul_comm (e:ℝ),mul_assoc,←Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) g.zp.le).trans (Ranges.span_le hp hm)
  have hw₁ : Stable e (fun p => w (Ranges.proj p)) := by
    intro p j
    simp only [Ranges.proj,shift]
    rw [mul_left_comm p.step e j]
    exact hj' .. 
  have s : Setup V r e H X A (fun p => w (Ranges.proj p)) :=
    ⟨g,hr,ht,(fun p h => ho _ _ _ ((hv p).mp h).1.1),hv.canSlide hj,hw₁,
      (fun p h => hw _ ((hv p).mp h).1.1),ho',h₁,h₂⟩
  exact (s.finite hn hh he ha hp' (fun m h =>
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans (hw' m h)) hE hc hl).trans hy

end Stride

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.StrideRate
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
namespace Stride
open Dot

variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N G : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ} {w : ι → ℝ}

theorem count (hr : Form s r b d) (hg : Count s G 0) :
    Count s (fun i => 2^depth (r i) (G i)) (1-b-d) :=
  ((hr.depth.div hg (by linarith only [hr.high,hr.du])).dyadic).adjust (sub_zero _)

theorem rate (hr : Form s r b d) (hg : Count s G 0) :
    Rate s (fun i => span (r i) (G i)) (-(1-b-d)) :=
  (hg.rate.mul hr.span).adjust (zero_add _)

theorem avg (hr : Form s r b d) (hg : Count s G 0) :
    Rate s (fun i => (2:ℝ)^depth (r i) (G i)) (1-b-d) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (count hr hg).rate

theorem price_rate (hr : Form s r b d) (hg : Count s G 0) (hn : Count s N (1/3))
    (hh : Rate s h (-(1/3))) (ha : Rate s A 0) :
    Rate s (fun i => totalPrice (h i) (G i*((r i).span/N i)) (N i) (depth (r i) (G i))
      (A i) (span (r i) (G i))) (1+(1-b-d)) := by
  have ht : Rate s (fun i => ((depth (r i) (G i)):ℝ)+1) 0 := by
    simpa only [Nat.log_pow (by decide : 1<2),Nat.cast_add,Nat.cast_one] using
      ((count hr hg).log2 1).rate
  have hu := (s.fixed zero_lt_one).add
    ((count hr hg).harmonic.smul (show (0:ℝ)<16 by norm_num))
  have hc := ha.smul (show (0:ℝ)<9*(2*π) by positivity)
  have hm := (hn.rate.mul (hc.mul ((rate hr hg).mul hu))).div
    (hh.mul (hg.rate.mul (hr.span.div hn.rate)))
  have hq := (ht.pow 2).mul (s.fixed (by norm_num : (0:ℝ)<4))
  exact ((hm.mul (avg hr hg)).mul hq).adjust (by norm_num;ring)

theorem gain (hr : Form s r b d) (hg : Count s G 0) (hn : Count s N (1/3))
    (hh : Rate s h (-(1/3))) (ha : Rate s A 0) (he : Rate s E (1-e))
    (hx : e<1/2-max b d) :
    ∀ᶠ i in s.l,(volume (r i) (Bal.amp (r i) (s.X i) 0) (h i):ℝ)*
      totalPrice (h i) (G i*((r i).span/N i)) (N i) (depth (r i) (G i)) (A i)
        (span (r i) (G i)) ≤ ((2:ℝ)^depth (r i) (G i)*E i)^2 := by
  have hl := (hr.volume_rate hh).rate.mul (price_rate hr hg hn hh ha)
  apply (hl.lt (((avg hr hg).mul he).pow 2) ?_).mono (fun _ h => h.le)
  have hu : min b d+max b d=b+d := min_add_max b d
  unfold spread
  push_cast
  linarith only [hu,hx]

end Stride

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.StrideType
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
namespace Stride
open Dot
variable {ι : Type*} {s : Scale ι} {r : ι → Ranges} {H k N G : ι → ℕ}
  {h A P E : ι → ℝ} {b d u e : ℝ} {w : ι → ℝ}
theorem applyBound {M : ι → ℕ} {v : ι → ℝ}
    (hr : Form s r b d) (hg : Count s G 0) (hn : Count s M (1/3)) (hv : Rate s v (-(1/3)))
    (hloc : ∀ᶠ i in s.l,(r i).Positioned (H i) (s.X i))
    (hm : ∀ᶠ i in s.l,v i*M i=2*π) (hh : ∀ᶠ i in s.l,v i ≤ h i)
    (hp : Rate s P (-u)) (he : Rate s E (1-e)) (he' : 0<e) (hu : e<u)
    (hc : ∀ᶠ i in s.l,span (r i) (G i)≤v i ∨
      Fee (r i) (G i) (M i) (power (s.X i) (r i)) (v i) (A i) (E i)) :
    ∀ᶠ i in s.l,Saving (r i) (G i) (H i) (s.X i) (h i) (A i) (P i) (s.X i^(1-e/2)) := by
  have hlo := (hr.low_rate hp hn).lt ((avg hr hg).mul he) (by linarith only [hu])
  have h₁ := (he.add he).lt (s.rpower (1-e/2)) (by rw [max_self];linarith)
  filter_upwards [hr.geometry hloc,hloc,hn.pos,hv.pos,hm,hr.hi.pos,
    hr.hi.le hr.m₀ (by linarith only [hr.high,hr.du]),hp.pos,hh,he.pos,hc,hlo,h₁,
    hg.pos,hg.le hr.depth (by linarith only [hr.high,hr.du])]
    with i g hl hn hv hm ht hle hp hh he hc hlo h₁ ho hfit
  exact sieve g hl.lowM hn hv hm ht hle hp.le hh he.le hc hlo.le h₁.le ho hfit

/-- Type I. The second variable has a subpower period, the divisor and the first variable can carry
arbitrary joint bounded weights. Any positive polynomial saving on the peak suffices. -/
theorem type_one (hr : Form s r b d) (hg : Count s G 0) (hn : Count s N (1/3)) (hh : Rate s h (-(1/3)))
    (hloc : ∀ᶠ i in s.l,(r i).Positioned (H i) (s.X i))
    (hm : ∀ᶠ i in s.l,h i*N i=2*π) (ha : Rate s A 0) (hp : Rate s P (-u))
    (he : 0<e) (hu : e<u) (hx : e<1/2-max b d) :
    ∀ᶠ i in s.l,Saving (r i) (G i) (H i) (s.X i) (h i) (A i) (P i) (s.X i^(1-e/2)) := by
  rcases lt_or_ge (b+d) (2/3) with hbd|hbd
  · exact applyBound hr hg hn hh hloc hm (Eventually.of_forall fun _ => le_rfl) hp
      (s.rpower _) he hu (((rate hr hg).lt hh (by linarith only [hbd])).mono
        (fun _ h => Or.inl h.le))
  have h₁ := hr.pad_rate hr.cell_rate hn hbd
  have h₂ := hr.rate_mesh hn hbd
  apply applyBound hr hg h₁ h₂ hloc _ _ hp (s.rpower _) he hu
    (((hr.thin hn h₂).and (gain hr hg h₁ h₂ ha (s.rpower _) hx)).mono fun _ h => Or.inr h)
  · filter_upwards [h₁.pos] with i hi
    exact div_mul_cancel₀ _ (Nat.cast_pos.mpr hi).ne'
  · filter_upwards [hm,hn.pos,hh.pos] with i he hn h
    rw [mesh,div_le_iff₀ (by unfold pad; positivity),←he]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right ..)) h.le


end Stride

end Single

end ChenMoving.Mellin
end
end
