import Conjectures.Goldbach.Ogp06ModelDivisor.Long.Clip
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual

section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GoldbachQuasiRh
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Gain.Double

variable {H d q Q x y m n k N M h s i j b : ℕ} {L B C D R G E w t : ℝ}
  {β γ σ : ℕ → ℂ} {P U V : ℕ → Prop} {F : ℕ → ℝ} {Z : Column}
open Real (log)

abbrev Source := (ℕ → ℂ) → Prop

variable {Λ : Source}

def Segment (P : ℕ → Prop) : Prop :=
  ∀ ⦃a b c : ℕ⦄, a ≤ b → b ≤ c → P a → P c → P b

def Bend (Λ : Source) (R : ℝ) (β : ℕ → ℂ) : Prop :=
  ∃ (γ : ℕ → ℂ) (d q : ℕ) (P U : ℕ → Prop), Λ γ ∧ 0 < d ∧ (d:ℝ) ≤ R ∧
    0 < q ∧ (q:ℝ) ≤ R ∧ Cycle q P ∧ Segment U ∧
    ∀ n, β n = if P n ∧ U n then γ (d*n) else 0

lemma Segment.both (hu : Segment U) (hv : Segment V) : Segment (fun n => U n ∧ V n) :=
  fun _ _ _ h₁ h₂ ha hc => ⟨hu h₁ h₂ ha.1 hc.1,hv h₁ h₂ ha.2 hc.2⟩

lemma Segment.by_mul (hu : Segment U) (d : ℕ) : Segment (fun n => U (d*n)) :=
  fun _ _ _ h₁ h₂ => hu (Nat.mul_le_mul_left d h₁) (Nat.mul_le_mul_left d h₂)

lemma seg_Ioc (x y : ℕ) : Segment (fun n => n ∈ Ioc x y) :=
  fun _ _ _ h₁ h₂ ha hc => mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1.trans_le h₁,h₂.trans (mem_Ioc.mp hc).2⟩

lemma seg_single (m : ℕ) : Segment (fun n => n = m) := fun _ _ _ h₁ h₂ ha hc => by omega

lemma Bend.sub (hb : Bend Λ R β) (hr : R ≤ B) : Bend Λ B β := by
  obtain ⟨g,d,q,P,U,h,hd,hd',hq,hq',hp,hu,hg⟩ := hb
  exact ⟨g,d,q,P,U,h,hd,hd'.trans hr,hq,hq'.trans hr,hp,hu,hg⟩

lemma Bend.trim (hb : Bend Λ R β) (hv : Segment V) :
    Bend Λ R (fun n => if V n then β n else 0) := by
  obtain ⟨g,d,q,P,U,h,hd,hd',hq,hq',hp,hu,hg⟩ := hb
  refine ⟨g,d,q,P,_,h,hd,hd',hq,hq',hp,hu.both hv,fun n => ?_⟩
  by_cases he : V n <;> simp [he,hg]

lemma bend_init (h : Λ β) (hd : 0 < d) (hd' : (d:ℝ) ≤ R)
    (hq : 0 < q) (hq' : (q:ℝ) ≤ R) :
    Bend Λ R (Gain.avoid q (fun n => β (d*n))) := by
  refine ⟨β,d,q,(fun n => n.Coprime q),fun _ => True,h,hd,hd',hq,hq',?_,
    fun _ _ _ _ _ _ _ => trivial,fun n => by simp [Gain.avoid]⟩
  intro m n he
  exact congrArg (· = 1) he.gcd_eq

lemma Bend.compress (hb : Bend Λ R β) (hr : 0 ≤ R)
    (hd : 0 < d) (hdq : d ∣ q) (hq : 0 < q) (hq' : (q:ℝ) ≤ B)
    (hv : Segment V) (N : ℕ) :
    Bend Λ (R*B) (fun n => if V n ∧ d*n ∈ Ioc N (2*N) ∧ (d*n).gcd q = d then β (d*n) else 0) := by
  obtain ⟨g,u,s,P,U,h,hu,hu',hs,hs',hp,hw,hg⟩ := hb
  let A := fun n : ℕ => (d*n).gcd q = d
  have ha : Cycle q A := fun _ _ he => congrArg (· = d) (he.mul_left d).gcd_eq
  have he : Cycle s (fun n => P (d*n)) := fun _ _ e => hp (e.mul_left d)
  have hseg := (hw.by_mul d).both (hv.both ((seg_Ioc N (2*N)).by_mul d))
  refine ⟨g,u*d,s*q,_,_,h,Nat.mul_pos hu hd,?_,Nat.mul_pos hs hq,?_,
    (he.widen (dvd_mul_right _ _)).and (ha.widen (dvd_mul_left _ _)),hseg,fun n => ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul hu' ((Nat.cast_le.mpr (Nat.le_of_dvd hq hdq)).trans hq') (by positivity) hr
  · rw [Nat.cast_mul]
    exact mul_le_mul hs' hq' (by positivity) hr
  simp only [A,hg,mul_assoc u d n]
  split_ifs <;> first | rfl | tauto

end OGP.Gain.Double
end
end

section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GoldbachQuasiRh
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Gain.Double

variable {H d q Q x y m n k N M h s i j b : ℕ} {L B C D R G E w t : ℝ}
  {β γ σ : ℕ → ℂ} {P U V : ℕ → Prop} {F : ℕ → ℝ} {Z : Column}
open Real (log)
variable {Λ : Source}

def Prefix (β : ℕ → ℂ) (w E : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ w → ∀ P : ℕ → Prop, Cycle q P →
    ∀ x : ℕ, ‖∑ n ∈ range x, if P n then β n else 0‖ ≤ x*E

lemma segment_prefix (hu : Segment U) (he : 0 ≤ E)
    (h : ∀ a ≤ x, ‖∑ n ∈ range a, β n‖ ≤ a*E) :
    ‖∑ n ∈ range x, if U n then β n else 0‖ ≤ 2*x*E := by
  rw [← sum_filter]
  let I := (range x).filter U
  by_cases hn : I.Nonempty
  · let a := I.min' hn
    let b := I.max' hn
    obtain ⟨ha,ha'⟩ := mem_filter.mp (I.min'_mem hn)
    obtain ⟨hb,hb'⟩ := mem_filter.mp (I.max'_mem hn)
    have hb₁ : b+1 ≤ x := mem_range.mp hb
    have ha₁ : a ≤ b := I.min'_le _ (I.max'_mem hn)
    have hs : (range x).filter U = range (b+1) \ range a := by
      ext n
      rw [Finset.mem_sdiff,mem_range,mem_range,not_lt,Nat.lt_succ_iff]
      exact ⟨fun hn' => ⟨I.le_max' _ hn',I.min'_le _ hn'⟩,fun ht =>
        mem_filter.mpr ⟨mem_range.mpr (ht.1.trans_lt (mem_range.mp hb)),hu ht.2 ht.1 ha' hb'⟩⟩
    rw [hs,sum_sdiff_eq_sub (range_mono (by omega))]
    refine (norm_sub_le _ _).trans ((add_le_add (h _ hb₁) (h a (by omega))).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show b+1+a ≤ 2*x by omega)) he
  rw [show (range x).filter U = ∅ from not_nonempty_iff_eq_empty.mp hn,sum_empty,norm_zero]
  positivity

def along (d : ℕ) (P : ℕ → Prop) (n : ℕ) := d ∣ n ∧ P (n/d)

lemma along_cycle (hd : 0 < d) (hp : Cycle q P) : Cycle (d*q) (along d P) := by
  intro m n h
  have he := h.dvd_iff (dvd_mul_right d q)
  by_cases hm : d ∣ m
  · have hn := he.mp hm
    have h' : d*(m/d) ≡ d*(n/d) [MOD d*q] := by
      rw [Nat.mul_div_cancel' hm,Nat.mul_div_cancel' hn]
      exact h
    simp only [along,hm,hn,true_and,hp (Nat.ModEq.mul_left_cancel' hd.ne' h')]
  simp [along,hm,mt he.mpr hm]

lemma along_sum (hd : 0 < d) (x : ℕ) (P : ℕ → Prop) (β : ℕ → ℂ) :
    (∑ n ∈ range x, if P n then β (d*n) else 0) =
    ∑ n ∈ range (d*x), if along d P n then β n else 0 := by
  rw [← sum_filter,← sum_filter]
  refine sum_nbij' (fun p => d*p) (fun n => n/d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hp,hv⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hp) hd),
      dvd_mul_right _ _,by rwa [Nat.mul_div_cancel_left _ hd]⟩
  · intro n hn
    obtain ⟨hn,_,hv⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr
      (by rw [mul_comm];exact mem_range.mp hn)),hv⟩
  · exact fun p _ => Nat.mul_div_cancel_left p hd
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2.1

lemma bend_prefix (hb : Bend Λ R β) (hr : 0 ≤ R) (he : 0 ≤ E)
    (h : ∀ γ, Λ γ → Prefix γ (R^3) E) :
    Prefix β R (2*R*E) := by
  obtain ⟨g,d,u,U,V,hg,hd,hd',hu,hu',hU,hV,hb⟩ := hb
  intro q hq hq' P hp x
  let A : ℕ → Prop := fun n => P n ∧ U n
  let F := fun n => @ite ℂ (A n) (Classical.propDecidable _) (g (d*n)) 0
  have hh (a : ℕ) (_ : a ≤ x) : ‖∑ n ∈ range a, F n‖ ≤ a*(R*E) := by
    have hq₀ : (↑(d*(q*u)):ℝ) ≤ R^3 := by
      push_cast; rw [show R^3=R*(R*R) by ring];gcongr
    unfold F
    rw [along_sum hd a A g]
    refine (h _ hg _ (Nat.mul_pos hd (Nat.mul_pos hq hu)) hq₀ _
      (along_cycle hd ((hp.widen (dvd_mul_right q u)).and (hU.widen (dvd_mul_left u q)))) (d*a)).trans ?_
    rw [Nat.cast_mul,mul_comm (d:ℝ),mul_assoc]
    gcongr
  refine le_trans (le_of_eq ?_) ((segment_prefix hV (by positivity) hh).trans_eq (by ring))
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [hb]
  unfold F A
  split_ifs <;> first | rfl | tauto

end OGP.Gain.Double
end
end

section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GoldbachQuasiRh
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Gain.Double

variable {H d q Q x y m n k N M h s i j b : ℕ} {L B C D R G E w t : ℝ}
  {β γ σ : ℕ → ℂ} {P U V : ℕ → Prop} {F : ℕ → ℝ} {Z : Column}
open Real (log)
variable {Λ : Source}

lemma char_expand (β : ℕ → ℂ) (hq : 0 < q) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    β n * χ (n : ZMod q) =
    ∑ b ∈ range q, (if res q b n then β n else 0) * χ (b : ZMod q) := by
  have he := (Nat.mod_modEq n q).symm
  rw [sum_eq_single_of_mem _ (mem_range.mpr (Nat.mod_lt n hq)),ite_eq_left
    (show res q (n % q) n from he),← (ZMod.natCast_eq_natCast_iff _ _ _).mpr he]
  intro b hb hne
  have hh : ¬ res q b n := fun h => hne ((h.symm.trans he).eq_of_lt_of_lt
    (mem_range.mp hb) (Nat.mod_lt n hq))
  rw [ite_eq_right hh,zero_mul]

lemma Prefix.twisted (hf : Prefix β w E) (hq : 0 < q) (hq' : (q:ℝ) ≤ w)
    (χ : DirichletCharacter ℂ q) (x : ℕ) :
    ‖∑ n ∈ range x, β n * χ (n : ZMod q)‖ ≤ q * (x*E) := by
  simp_rw [char_expand β hq χ]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (x*E) ?_).trans_eq ?_)
  · intro b _
    rw [← sum_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
      (hf _ hq hq' _ (cycle_res q b) x)
  rw [nsmul_eq_mul,card_range]

lemma Prefix.wave (hf : Prefix β w E) (he : 0 ≤ E) (hN : 0 < N)
    (hq : 0 < q) (hq' : (q:ℝ) ≤ w) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖q30 N β q χ t‖ ≤ 3*(2+|t|)*q*E := by
  have hv := abel_short (M:=N) (a:=N) (b:=2*N) hN le_rfl le_rfl
    (show 0 ≤ q*((3:ℝ)*N*E) by positivity) (abs_nonneg t)
    (fun n => β n * χ (n:ZMod q)) (phase t)
    (fun x hx => (hf.twisted hq hq' χ (x+1)).trans (by
      have hs : ((x+1:ℕ):ℝ) ≤ 3*N := by exact_mod_cast (show x+1 ≤ 3*N by
        have := (mem_Icc.mp hx).2; omega)
      gcongr))
    (fun n hn => (phase_unit t (hN.trans (mem_Ioc.mp hn).1)).le)
    (fun n hn => (phase_step (hN.trans (mem_Ioc.mp hn).1) t).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (Nat.cast_le.mpr
        (mem_Ioc.mp hn).1.le)))
  rw [q30,norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
  field_simp

lemma short_unit (Z : Column) (hM : 0 < M) (h q : ℕ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) : ‖shortPoly M h Z 0 q χ t‖ ≤ 1 := by
  rw [shortPoly,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),mul_one]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans_eq ?_)
  · intro n hn
    have hn' := hM.trans (mem_Ioc.mp hn).1
    rw [add_zero,norm_mul,show ‖(n:ℂ)^((t:ℂ)*Complex.I)‖ = 1 from phase_unit t hn',mul_one]
    split
    · rw [mul_one]
      exact unit_mul (χ.norm_le_one _) (Z.bound n)
    simp
  rw [nsmul_eq_mul,mul_one,Nat.card_Ioc,show 2*M-M=M by omega]

end OGP.Gain.Double
end
end

section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GoldbachQuasiRh
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Gain.Double

variable {H d q Q x y m n k N M h s i j b : ℕ} {L B C D R G E w t : ℝ}
  {β γ σ : ℕ → ℂ} {P U V : ℕ → Prop} {F : ℕ → ℝ} {Z : Column}
open Real (log)
variable {Λ : Source}

def late (F : ℕ → ℝ) (H : ℕ) (B : ℝ) (n : ℕ) : ℂ :=
  if ⌊(H:ℝ)^(1/2:ℝ)⌋₊ < n ∧ n ≤ H then ((F n / B : ℝ) : ℂ) else 0

lemma late_unit (hb : 0 < B) (h : ∀ n, |F n| ≤ B) (H n : ℕ) :
    ‖late F H B n‖ ≤ 1 := by
  rw [late]
  split
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hb,div_le_one hb];exact h _
  simp

lemma late_sum (F : ℕ → ℝ) (P : ℕ → Prop) (B : ℝ) (H x : ℕ) :
    (∑ n ∈ range x, if P n then late F H B n else 0) =
    (((∑ n ∈ Ioc ⌊(H:ℝ)^(1/2:ℝ)⌋₊ (min (x-1) H), mask P F n)/B:ℝ):ℂ) := by
  have hi : Ioc ⌊(H:ℝ)^(1/2:ℝ)⌋₊ (min (x-1) H) =
      (range x).filter (fun n => ⌊(H:ℝ)^(1/2:ℝ)⌋₊ < n ∧ n ≤ H) := by
    ext n;rw [mem_Ioc,mem_filter,mem_range,le_min_iff];omega
  rw [hi,sum_div,Complex.ofReal_sum,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : P n <;> simp [mask,late,hp]

lemma range_total (ha : SmallAP F H w E) (hH : 0 < H) (hq : 0 < q) (hq' : (q:ℝ) ≤ w)
    (hp : Cycle q P) (hx : (H:ℝ)^(1/2:ℝ) ≤ R) (hx' : R ≤ H) :
    |∑ n ∈ Icc 1 ⌊R⌋₊, mask P F n| ≤ R * log H ^ E := by
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hx
  have he := ha R hx hx' q hq hq' P hp
  rw [normSum,abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm] at he
  exact he

lemma late_prefix (ha : SmallAP F H w E) (hH : 0 < H) (hb : 1 ≤ B) :
    Prefix (late F H B) w (2 * log H ^ E) := by
  have hl := log_nn H
  intro q hq hq' P hp x
  rw [late_sum,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans_le hb)]
  refine (div_le_self (abs_nonneg _) hb).trans ?_
  let a := (H:ℝ)^(1/2:ℝ)
  let b := min (x-1) H
  by_cases hv : b ≤ ⌊a⌋₊
  · rw [Ioc_eq_empty_of_le hv,sum_empty,abs_zero];positivity
  have hv' := lt_of_not_ge hv
  have hb' : a ≤ b := (Nat.lt_of_floor_lt hv').le
  have hbH : (b:ℝ) ≤ H := Nat.cast_le.mpr (min_le_right _ _)
  have hbx : (b:ℝ) ≤ x := Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _))
  have he := range_total ha hH hq hq' hp hb' hbH
  have hd := range_total ha hH hq hq' hp (le_refl a) (hb'.trans hbH)
  rw [Nat.floor_natCast] at he
  rw [show Ioc ⌊a⌋₊ b = Icc 1 b \ Icc 1 ⌊a⌋₊ by
    ext n;rw [Finset.mem_sdiff,mem_Ioc,mem_Icc,mem_Icc];omega,
    sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hv'.le)]
  refine (abs_sub _ _).trans ((add_le_add he hd).trans ?_)
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end OGP.Gain.Double
end
end

section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model GoldbachQuasiRh
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Gain.Double

variable {H d q Q x y m n k N M h s i j b : ℕ} {L B C D R G E w t : ℝ}
  {β γ σ : ℕ → ℂ} {P U V : ℕ → Prop} {F : ℕ → ℝ} {Z : Column}
open Real (log)
variable {Λ : Source}

abbrev Side := ℕ → ℕ → Source
abbrev Panels := ℕ → Family

def Saves (A : Panels) (Γ : Side) : Prop :=
  ∀ {B D : ℝ}, 1 ≤ B → 1 ≤ D → ∀ᶠ p : ℕ in atTop, ∀ᶠ H : ℕ in atTop, let L := log H
    ∀ h Q M : ℕ, ∀ Z : Column, 1 ≤ h → h ≤ H → (h:ℝ) ≤ L^B →
    1 ≤ Q → (Q:ℝ) ≤ L^B → A p H h M Z →
    ∀ N : ℕ, 1 ≤ N → ∀ β, Bend (Γ p H) (L^B) β →
    ∀ χ : DirichletCharacter ℂ Q, ∀ t : ℝ, |t| ≤ (H:ℝ)^2 →
    ‖shortPoly M h Z 0 Q χ t‖ ≤ L^(-D) ∨ ‖q30 N β Q χ t‖ ≤ L^(-D)

def high (θ : ℕ → ℝ) : Panels := fun p H h M Z =>
  ∀ Q : ℕ, 1 ≤ Q → (Q:ℝ) ≤ log H ^ (p:ℝ) →
    ∀ χ : DirichletCharacter ℂ Q, ∀ t : ℝ, log H ^ (θ p) ≤ |t| → |t| ≤ (H:ℝ)^2 →
    ‖shortPoly M h Z 0 Q χ t‖ ≤ log H ^ (-(p:ℝ))

def need (θ : ℕ → ℝ) (p : ℕ) := -(θ p + 3*p + 1)

def low (θ : ℕ → ℝ) : Side := fun p H β =>
  Prefix β ((log H ^ (p:ℝ))^3) (log H ^ (need θ p))

lemma budget (hl : 18 ≤ L) (ht : 0 ≤ G) (p : ℕ) :
    3 * (2+L^G) * L^(p:ℝ) * (2 * L^(p:ℝ) * L^(-(G+3*p+1))) ≤ L^(-(p:ℝ)) := by
  have hl₁ : 1 ≤ L := by linarith
  have hl' := zero_lt_one.trans_le hl₁
  have he : 2+L^G ≤ 3*L^G := by linarith [Real.one_le_rpow hl₁ ht]
  calc
    _ ≤ 3 * (3*L^G) * L^(p:ℝ) * (2 * L^(p:ℝ) * L^(-(G+3*p+1))) := by gcongr
    _ = 18 * (L^G * L^(p:ℝ) * L^(p:ℝ) * L^(-(G+3*p+1))) := by ring
    _ ≤ L * (L^G * L^(p:ℝ) * L^(p:ℝ) * L^(-(G+3*p+1))) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hl',← Real.rpow_add hl',← Real.rpow_add hl',
        mul_comm,← Real.rpow_add_one hl'.ne']
      ring_nf

theorem meet {θ : ℕ → ℝ} (ht : ∀ p, 0 ≤ θ p) : Saves (high θ) (low θ) := by
  intro B D _ _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop D] with p hp hD
  filter_upwards [logs.eventually_ge_atTop 18] with H hl L h Q M Z _ _ _ hQ hQ' ha N hN β hb χ t hh
  have h₁ : 1 ≤ L := by change 18 ≤ L at hl;linarith
  have h₀ := zero_lt_one.trans_le h₁
  have hb' := Real.rpow_le_rpow_of_exponent_le h₁ hp
  have hq := hQ'.trans hb'
  have hd := Real.rpow_le_rpow_of_exponent_le h₁ (neg_le_neg hD)
  rcases le_total (L^(θ p)) |t| with hu|hu
  · exact .inl ((ha Q hQ hq χ t hu hh).trans hd)
  right
  have he := bend_prefix (hb.sub hb') (by positivity)
    (show 0 ≤ L ^ need θ p by positivity) (fun _ hx => hx)
  refine (he.wave (by positivity) hN hQ hq χ t).trans (le_trans ?_ ((budget hl (ht p) p).trans hd))
  change 3*(2+|t|)*Q*(2*L^(p:ℝ)*L^need θ p) ≤ 3*(2+L^(θ p))*L^(p:ℝ)*(2*L^(p:ℝ)*L^need θ p)
  gcongr

end OGP.Gain.Double
end
end

section
section
/-! Frequency-integrated major-arc sums. The split by gcd and the support
arguments are adapted from Goldbach-Proofs contributors, Apache-2.0,
ChowlaTypicalLiouvilleCancellation, major_arc_chowla_bound. -/

open Finset ArithmeticFunction ChowlaMajor Filter
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace OGP.Gain.Double
open CU.MA

private lemma reduced_coprime {q h g N : ℕ} {β : ℕ → ℂ}
    (hβ : ∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h)
    (hg : g ∣ q) (hg0 : 0 < g) {n : ℕ} (hn : g * n ∈ Ioc N (2*N))
    (hgn : (g * n).gcd q = g) (hnz : β (g * n) ≠ 0) :
    n.Coprime ((q / g) * h) := by
  have hc : n.Coprime h := (hβ _ hn hnz).coprime_dvd_left (dvd_mul_left n g)
  have hq : n.Coprime (q / g) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_of_mul_eq_mul_left hg0
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hg, hgn, mul_one]
  exact hq.mul_right hc

lemma full_at_new {classB : Source} {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (hV : ∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p)
    {h q M N : ℕ} {Z : Column} (hh : 1 ≤ h) (hq : 1 ≤ q) (hM : 1 ≤ M) (hNq : q ≤ N)
    {L A U Y T B : ℝ} (hL : 8 ≤ L) (hql : (q : ℝ) ≤ L^A) (hY : 0 ≤ Y) (hB : 0 ≤ B)
    (hcop_b : ∀ b ∈ prodSet P, b.Coprime (q*h))
    (hcop_m : ∀ m ∈ Ioc M (2*M), m.Coprime h → Z.value m ≠ 0 → m.Coprime (q*h))
    (β : ℕ → ℂ) (j a : ℤ) (ω : ℝ)
    (hβ : ∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ B)
    (hβ_cop : ∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h)
    (hbend : Bend classB L β)
    (hc : ∀ s : ℕ, s ∣ q → ∀ n : ℕ, 1 ≤ n → n ≤ 2 * N → ∀ b : ℕ → ℂ,
      (∀ i ∈ Ioc n (2*n), ‖b i‖ ≤ B) → Bend classB (L*L^A) b →
      on (fun t => BChar P h (s*h) M n Z j q a ω t b) T ≤ L^U * Y / ((M:ℝ)*n)) :
    on (fun t => Pwr P h (q*h) M N Z j q a ω t β) T ≤
      (((2:ℝ)^j * (∏ i : Fin k, P.V i))^2 * ((M:ℝ)*N)) * L^(U + A + 10) * Y := by
  let E := (2:ℝ)^j * (∏ i : Fin k, P.V i)
  let K := E^2 * ((M:ℝ)*N)
  have hK : 0 ≤ K := by unfold K; positivity
  let b₁ (g n : ℕ) : ℂ :=
    if n ∈ Ioc (N / g) (2 * (N / g)) ∧ g * n ∈ Ioc N (2 * N) ∧ (g * n).gcd q = g
    then β (g * n) else 0
  let b₂ (g n : ℕ) : ℂ :=
    if n = 2 * (N / g) + 1 ∧ g * n ∈ Ioc N (2 * N) ∧ (g * n).gcd q = g
    then β (g * n) else 0
  let W (s n : ℕ) (b : ℕ → ℂ) := fun t => UnitPwr P h (s*h) M n Z j q a ω t b
  have hW (s n : ℕ) (b : ℕ → ℂ) : Continuous (W s n b) := by
    unfold W UnitPwr
    exact continuous_finsetSum _ fun r _ => (wave_continuous P h (s*h) M n Z j q a ω b r).norm.pow 2
  have hub (s : ℕ) (hs : s ∣ q) (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2*N) (b : ℕ → ℂ)
      (hbn : ∀ i ∈ Ioc n (2*n), ‖b i‖ ≤ B)
      (hshape : Bend classB (L*L^A) b)
      (hbc : ∀ i ∈ Ioc n (2*n), b i ≠ 0 → i.Coprime (s*h)) :
      on (W s n b) T ≤ 2 * K * (L^U * Y) := by
    have hsh : s*h ∣ q*h := Nat.mul_dvd_mul_right hs h
    have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs hq
    let _ : NeZero (s*h) := ⟨by positivity⟩
    refine on_normalized_bound (E := E) (M := M) (N := N) (n := n)
      (by positivity) (by positivity) (by exact_mod_cast hnN)
      (by positivity) ?_ (hc s hs n hn hnN b hbn hshape)
    intro t
    exact parseval P hV hM hn j a ω t hB hbn
      (fun i hi => (hcop_b i hi).coprime_dvd_right hsh)
      (fun m hm hmh hz => (hcop_m m hm hmh hz).coprime_dvd_right hsh) hbc
  refine le_trans ?_ (on_divisor_cost (U := U) hL hq hql hK hY)
  refine on_reduced_bound
    (G₁ := fun g => W (q/g) (N/g) (b₁ g))
    (G₂ := fun g => W (q/g) (N/g+1) (b₂ g))
    (pwr_continuous P h (q*h) M N Z j q a ω β)
    (fun _ _ => hW _ _ _) (fun _ _ => hW _ _ _)
    (fun t => dyadic_gcd_reduction P hq hh hM hNq j a ω t hcop_b hcop_m hβ_cop) ?_
  intro g hg
  have hgd := (Nat.mem_divisors.mp hg).1
  have hgp : 0 < g := Nat.pos_of_mem_divisors hg
  have hgN : g ≤ N := (Nat.le_of_dvd hq hgd).trans hNq
  have hNp : 1 ≤ N / g := Nat.div_pos hgN hgp
  have hu := Nat.div_le_self N g
  have hu' := Nat.div_dvd_of_dvd hgd
  constructor
  · refine hub _ hu' _ hNp (by omega) _ ?_ ?_ ?_
    · intro i _
      unfold b₁
      split
      · rename_i hi; exact hβ _ hi.2.1
      · exact (norm_zero.le.trans hB)
    · convert hbend.compress (by linarith) hgp hgd hq hql (seg_Ioc (N/g) (2*(N/g))) N using 1
      funext n;unfold b₁;split_ifs <;> rfl
    · intro i _ hi
      unfold b₁ at hi
      split at hi
      · rename_i hp; exact reduced_coprime hβ_cop hgd hgp hp.2.1 hp.2.2 hi
      · exact absurd rfl hi
  · refine hub _ hu' _ (by omega) (by omega) _ ?_ ?_ ?_
    · intro i _
      unfold b₂
      split
      · rename_i hi; exact hβ _ hi.2.1
      · exact (norm_zero.le.trans hB)
    · convert hbend.compress (by linarith) hgp hgd hq hql (seg_single (2*(N/g)+1)) N using 1
      funext n;unfold b₂;split_ifs <;> rfl
    · intro i _ hi
      unfold b₂ at hi
      split at hi
      · rename_i hp; exact reduced_coprime hβ_cop hgd hgp hp.2.1 hp.2.2 hi
      · exact absurd rfl hi

end OGP.Gain.Double
end
end
end

section
variable {A : OGP.Gain.Double.Panels} {Γ : OGP.Gain.Double.Side}

/-!
Adapted from Goldbach-Proofs contributors, Apache-2.0,
ChowlaLiouvilleUniformShifts.CuHybridKernel and CuHybrid.
For arbitrary prime subsets the exceptional frequencies depend on
the character. Use their total measure and the small shift bound.
-/

open Finset Filter GoldbachQuasiRh MeasureTheory
open CU.MA (on bad_pay q30_bound)
open CU.MA.Hybrid (mean trivial_pay saving_pay log_le)
open scoped Classical
noncomputable section
namespace OGP.Gain.Double.Hybrid

theorem kernel (hcol : Saves A Γ)
    {ε A0 C_beta D A1 E : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) (hE : 1 ≤ E)
    (U : ℝ) (hU : 0 < U) :
    ∀ᶠ stage : ℕ in atTop, ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
    ∀ (h q s M N : ℕ) (Z : Column), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → s ∣ q → (h:ℝ) ≤ L^U →
    1 ≤ M → 1 ≤ N → A stage H h M Z → M*N ≤ 2*H →
    ∀ (β : ℕ → ℂ) (R : ℝ), Bend (Γ stage H) (L*L^A0) β → (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    1 ≤ R → R ≤ (H:ℝ) → (M:ℝ)*N ≤ 2 * R * ((s*h:ℕ):ℝ) →
    ∀ A : DirichletCharacter ℂ (s*h) → ℝ → ℝ, (∀ χ, Continuous (A χ)) →
    (∀ χ t, A χ t ≤ 16) →
    (∀ χ, (volume {t : ℝ | |t| ≤ (H:ℝ)^2 ∧ L^(-(D+A1+2*C_beta+20)) < A χ t}).toReal ≤ L^E) →
    let B := fun (χ : DirichletCharacter ℂ (s*h)) (t : ℝ) =>
      ‖shortPoly M h Z 0 (s*h) χ t * q30 N β (s*h) χ t‖^2
    let F := fun t => ((s*h).totient:ℝ)⁻¹ * ∑ χ, A χ t * B χ t
    (∀ T : ℝ, R ≤ T → on F T ≤ L^(2*C_beta+10)*T/((M:ℝ)*N)) ∧
    on F (R * L^A1) ≤ L^(-D)*R/((M:ℝ)*N) := by
  let A2 := A0+U
  have hA2 : 1 ≤ A2 := by unfold A2; linarith
  let D2 := D+A2+E+2*C_beta+20
  have hD2 : 1 ≤ D2 := by unfold D2; linarith
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hcol (B:=A2+1) (by linarith) hD2] with stage hpair
  filter_upwards [hpair, bad_pay hA2 hCb hD hE, log_le A1,
    ht.eventually_ge_atTop 16, eventually_ge_atTop 1]
    with H hsupp hpay hpow hL hH L h q s M N Z hd hh hq hqL hs hhL hM hN hM' hMN
      β R hbent hβ hR hRH hsize A hc h16 hgood B F
  have hl : 16 ≤ L := hL
  have hlp : 0 < L := by linarith
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hhH := Nat.le_of_dvd hH hd
  have hQ : 0 < s*h := Nat.mul_pos (Nat.pos_of_dvd_of_pos hs hq) hh
  have : NeZero (s*h) := ⟨hQ.ne'⟩
  have hφ : 0 < ((s*h).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hQL : ((s*h:ℕ):ℝ) ≤ L^A2 := by
    rw [Nat.cast_mul,show A2 = A0+U from rfl,Real.rpow_add hlp]
    exact mul_le_mul ((Nat.cast_le.mpr (Nat.le_of_dvd hq hs)).trans hqL)
      hhL (by positivity) (by positivity)
  have hQLH : ((s*h:ℕ):ℝ) ≤ L^A2 * H :=
    hQL.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hH))
  have hhL' : (h:ℝ) ≤ L^A2 := hhL.trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold A2; linarith))
  have hB (χ) : Continuous (B χ) := hls_continuous M h Z N β (s*h) χ
  have hB₀ (χ t) : 0 ≤ B χ t := sq_nonneg _
  have hls' (T : ℝ) (hT : R ≤ T) :
      (∑ χ, ∫ t in Set.Icc (-T) T, B χ t) ≤
        ((s*h).totient:ℝ) * L^(2*C_beta+9)*T/((M:ℝ)*N) := by
    exact hls (Z := Z) (H := H) (h := h) (s := s) (β := β) (C_beta := C_beta)
      (show 10 ≤ L by linarith) hM hN hMN hβ (hR.trans hT)
      (hsize.trans (by gcongr))
  constructor
  · intro T hT
    have h0 := mean A B ∅ (q := 0) le_rfl hφ (show (0:ℝ) ≤ 16 by norm_num)
      (V := 0) le_rfl (W := 0) le_rfl hc hB hB₀ (fun i t _ _ => h16 i t)
      (fun _ hi => False.elim (notMem_empty _ hi)) (hls' T hT)
    simp only [Nat.cast_zero,mul_zero,add_zero] at h0
    exact h0.trans (trivial_pay hl (hr.trans hT) (by positivity))
  · let T := R * L^A1
    have hT : R ≤ T := le_mul_of_one_le_right hr
      (Real.one_le_rpow (by linarith) (zero_le_one.trans hA1))
    have hTH : T ≤ (H:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul hRH hpow (by positivity) (by positivity)
    have hbig := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ L by linarith)
      (show A2 ≤ A2+1 by linarith)
    have hc' : L*L^A0 ≤ L^(A2+1) := by
      rw [mul_comm,← Real.rpow_add_one hlp.ne']
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold A2;linarith)
    have hsmall := hsupp h (s*h) M Z hh hhH (hhL'.trans hbig) hQ (hQL.trans hbig) hM'
      N hN β (hbent.sub hc')
    have hbad : ∀ χ t, |t| ≤ T →
        A χ t * B χ t ≤ 16 * (L^(-D2) * L^C_beta)^2 := by
      intro χ t htt
      refine mul_le_mul (h16 χ t) ?_ (hB₀ χ t) (by norm_num)
      unfold B
      rw [norm_mul]
      apply pow_le_pow_left₀ (by positivity)
      rcases hsmall χ t (htt.trans hTH) with hlft|hrgt
      · exact mul_le_mul hlft (q30_bound hN (by positivity) hβ χ t)
          (norm_nonneg _) (by positivity)
      exact (mul_le_of_le_one_left (norm_nonneg _) (short_unit Z hM h _ χ t)).trans
        (hrgt.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) hCb)))
    have h0 := ASingle.MA.Hybrid.sparse_mean A B (CU.MA.Spot.nchar (s*h)) hTH hφ
      (δ := L^(-(D+A1+2*C_beta+20))) (by positivity) (V := L^E) (by positivity)
      (W := 16 * (L^(-D2) * L^C_beta)^2) (by positivity)
      hc hB hB₀ hgood hbad (hls' T hT)
    refine h0.trans ?_
    exact (add_le_add (saving_pay hl hr (by positivity))
      (hpay (s*h) (s*h) M N hM hN hQL hQLH R hR hsize)).trans_eq (add_halves _)

end OGP.Gain.Double.Hybrid

open ChowlaMajor ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators
namespace OGP.Gain.Double
open CU.MA (hls_A_continuous)

theorem hybrid (hcol : Saves A Γ)
    {ε A0 C_beta D A1 : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) {k : ℕ} (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ stage : ℕ in atTop, ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (h q s M N : ℕ) (Z : Column), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → s ∣ q →
    1 ≤ M → 1 ≤ N → A stage H h M Z → M*N ≤ 2*H →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ → (h:ℝ) ≤ L^B →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*h) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
    ∀ (β : ℕ → ℂ) (j a : ℤ) (ω R : ℝ), Bend (Γ stage H) (L*L^A0) β → (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    |ω| ≤ 2*L^A0 → 1 ≤ R → R ≤ (H:ℝ) → (M:ℝ)*N ≤ 2 * R * ((s*h:ℕ):ℝ) →
    let F := fun t => BChar P h (s*h) M N Z j q a ω t β
    (∀ T : ℝ, R ≤ T → on F T ≤ L^(2*C_beta+10)*T/((M:ℝ)*N)) ∧
    on F (R * L^A1) ≤ L^(-D)*R/((M:ℝ)*N) := by
  obtain ⟨E,hE,hspot⟩ := ASingle.MA.spot hε hε'
    (show 1 ≤ D+A1+2*C_beta+20 by linarith) hk
  filter_upwards [Hybrid.kernel hcol hε hε' hA hCb hD hA1 hE B hB] with stage hhpair
  filter_upwards [hspot, hhpair]
    with H hpt hker L h q s M N Z hd hh hq hqL hs hM hN hM' hMN
      P hV hV₀ hhL hcop β j a ω R hbent hβ _hω hR hRH hsize F
  let A := fun χ t => ‖Anorm P (∏ i : Fin k, P.V i) j q a ω (s*h) χ t‖^2
  refine hker h q s M N Z hd hh hq hqL hs hhL hM hN hM' hMN
    β R hbent hβ hR hRH hsize A (hls_A_continuous P j q a ω (s*h)) ?_ ?_
  · intro χ t
    exact (pow_le_pow_left₀ (norm_nonneg _) (Anorm_le_four P hV j q a ω (s*h) χ t) 2).trans_eq
      (by norm_num)
  · exact hpt P hV hV₀ (fun i p hp => (hcop i p hp).2) q (s*h) j a ω

end OGP.Gain.Double
end

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsFull.
Use the larger smoothness parameter made possible by the refined Rankin estimate.
-/

/-!
Adapted from Goldbach-Proofs contributors, Apache-2.0,
ChowlaLiouvilleUniformShifts/CuFull.lean, itself adapted from
ChowlaTypicalLiouvilleCancellation. The gcd decomposition is unchanged.
For small shifts the hybrid estimate applies to arbitrary prime subpools.
-/
open Finset ArithmeticFunction ChowlaMajor Filter CU.MA
open scoped ArithmeticFunction.Moebius BigOperators Classical
open private CU.MA.fit from Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuFull
noncomputable section
namespace OGP.Gain.Double

theorem full (hcol : Saves A Γ)
    {ε A0 C_beta D A1 : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) {k : ℕ} (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ stage : ℕ in atTop, ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (h q M N : ℕ) (Z : Column), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → q ≤ N →
    1 ≤ M → 1 ≤ N → A stage H h M Z → M*N ≤ H →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ → (h:ℝ) ≤ L^B →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*h) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
    (∀ b ∈ prodSet P, b.Coprime (q*h)) →
    (∀ m ∈ Ioc M (2*M), m.Coprime h → Z.value m ≠ 0 → m.Coprime (q*h)) →
    ∀ (β : ℕ → ℂ) (j a : ℤ) (ω R : ℝ), Bend (Γ stage H) L β → (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) →
    |ω| ≤ 2*L^A0 → 1 ≤ R → R = (M:ℝ)*N/h →
    let F := fun t => Pwr P h (q*h) M N Z j q a ω t β
    let K := ((2:ℝ)^j * (∏ i : Fin k, P.V i))^2 * ((M:ℝ)*N)
    (∀ T : ℝ, R ≤ T → on F T ≤ K * L^(2*C_beta+A0+20)*T) ∧
    on F (R * L^A1) ≤ K * L^(-D)*R := by
  have hhy := OGP.Gain.Double.hybrid hcol hε hε' hA hCb
    (by linarith : 1 ≤ D + A0 + 10) hA1 hk B hB
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hhy] with stage hhy
  filter_upwards [hhy, ht.eventually_ge_atTop 8] with H hb hL
  intro L h q M N Z hhH hh hq hql hNq hM _ hMe hMN P hV hv hhB hpc hcop_b hcop_m
    β j a ω R hbent hβ hβ_cop hω hR he
  have hl : 8 ≤ L := hL
  have hw (s : ℕ) (hs : s ∣ q) (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2*N) (b : ℕ → ℂ)
      (hbn : ∀ i ∈ Ioc n (2*n), ‖b i‖ ≤ L^C_beta) (hbn' : Bend (Γ stage H) (L*L^A0) b) :
      let f := fun t => BChar P h (s*h) M n Z j q a ω t b
      (∀ T : ℝ, R ≤ T → on f T ≤ L^(2*C_beta+10)*T/((M:ℝ)*n)) ∧
      on f (R * L^A1) ≤ L^(-(D + A0 + 10))*R/((M:ℝ)*n) := by
    obtain ⟨hmn, hRH, hsq⟩ := CU.MA.fit hh hq hMN hs hnN hR he
    exact hb h q s M n Z hhH hh hq hql hs hM hn hMe hmn
      P hV hv hhB hpc b j a ω R hbn' hbn hω hR hRH hsq
  constructor
  · intro T hT
    have ht' : 0 ≤ T := by linarith
    rw [show 2*C_beta+A0+20 = (2*C_beta+10)+A0+10 by ring]
    exact OGP.Gain.Double.full_at_new P hV hh hq hM hNq hl hql ht' (by positivity) hcop_b hcop_m
      β j a ω hβ hβ_cop hbent (fun s hs n hn hnN b hbn hbd => (hw s hs n hn hnN b hbn hbd).1 T hT)
  · rw [show -D = (-(D + A0 + 10))+A0+10 by ring]
    exact OGP.Gain.Double.full_at_new P hV hh hq hM hNq hl hql (zero_le_one.trans hR) (by positivity)
      hcop_b hcop_m β j a ω hβ hβ_cop hbent (fun s hs n hn hnN b hbn hbd => (hw s hs n hn hnN b hbn hbd).2)

end OGP.Gain.Double
end

open Finset ArithmeticFunction ChowlaMajor Filter
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace OGP.Gain.Double
open CU.MA

private theorem weighted_reduction :
    ∃ C : ℝ, ∀ L R K B D : ℝ, 1 ≤ L → C ≤ L → 1 ≤ R → 0 ≤ K → 0 ≤ B → 1 ≤ D →
    ∀ F : ℝ → ℝ, Continuous F → (∀ t, 0 ≤ F t) → (∃ b : ℝ, ∀ t, F t ≤ b) →
    (∀ T : ℝ, R ≤ T → on F T ≤ K * L^B*T) →
    on F (R * L^(B+D+1)) ≤ K * L^(-(D+1))*R →
    (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u * (F t + F (t-u))) ≤ K * L^(-D)*R := by
  obtain ⟨c,hc,hk⟩ := kernel
  obtain ⟨d,_,ht⟩ := tails
  refine ⟨c*(1+d),?_⟩
  intro L R K B D hL hC hR hK hB hD F hFc hFn hFb hcoarse hstrong
  have hp := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le hR
  have hU : R ≤ R * L^(B+D+1) :=
    le_mul_of_one_le_right hr.le (Real.one_le_rpow hL (by linarith))
  have hu := ht F hFc hFn hFb R (R * L^(B+D+1)) (K * L^B) (K * L^(-(D+1))*R)
    hR hU (by positivity) (by positivity) hcoarse hstrong
  have hs : d*(K * L^B)*R^2/(R * L^(B+D+1)) = d*(K * L^(-(D+1))*R) := by
    rw [add_assoc B D 1, Real.rpow_add hp B (D+1), Real.rpow_neg hp.le]
    field_simp
  rw [hs] at hu
  calc
    _ ≤ c * ∫ t : ℝ, w R t * F t := hk R hR F hFc hFn hFb
    _ ≤ c * (K * L^(-(D+1))*R + d*(K * L^(-(D+1))*R)) :=
      mul_le_mul_of_nonneg_left hu hc.le
    _ = c*(1+d) * (K * L^(-(D+1))*R) := by ring
    _ ≤ L * (K * L^(-(D+1))*R) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = K * L^(-D)*R := by
      rw [show -(D+1) = -D-1 by ring,Real.rpow_sub hp,Real.rpow_one]
      field_simp

theorem weighted (hcol : Saves A Γ)
    {ε A0 C_beta D : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) {k : ℕ} (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ stage : ℕ in atTop, ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (h q M N : ℕ) (Z : Column), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → q ≤ N →
    1 ≤ M → 1 ≤ N → A stage H h M Z → M*N ≤ H →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ → (h:ℝ) ≤ L^B →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*h) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
    (∀ b ∈ prodSet P, b.Coprime (q*h)) →
    (∀ m ∈ Ioc M (2*M), m.Coprime h → Z.value m ≠ 0 → m.Coprime (q*h)) →
    ∀ (β : ℕ → ℂ) (j a : ℤ) (ω R : ℝ), Bend (Γ stage H) L β → (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) →
    |ω| ≤ 2*L^A0 → 1 ≤ R → R = (M:ℝ)*N/h →
    let F := fun t => Pwr P h (q*h) M N Z j q a ω t β
    let K := ((2:ℝ)^j * (∏ i : Fin k, P.V i))^2 * ((M:ℝ)*N)
    (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u * (F t + F (t-u))) ≤ K * L^(-D)*R := by
  let U := 2*C_beta+A0+20
  have hU : 0 ≤ U := by unfold U; linarith
  obtain ⟨C,hred⟩ := weighted_reduction
  have hlog : Filter.Tendsto (fun H : ℕ => Real.log (H:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hf := OGP.Gain.Double.full hcol (D := D+1) (A1 := U+D+1) hε hε' hA hCb
    (by linarith) (by linarith) hk B hB
  filter_upwards [hf] with stage hf
  filter_upwards [hf,hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop C] with H hf hL hC
  intro L h q M N Z hh hp hq hqL hqN hM hN hm hMN P hV h₀ hhB hpr hprod hunit
    β j a ω R hbent hβ hβ' hω hR hreq F K
  have hb := hf h q M N Z hh hp hq hqL hqN hM hN hm hMN P hV h₀ hhB hpr
    hprod hunit β j a ω R hbent hβ hβ' hω hR hreq
  exact hred L R K U D hL hC hR (by unfold K; positivity) hU hD F
    (pwr_continuous P h (q*h) M N Z j q a ω β)
    (pwr_nonneg P h (q*h) M N Z j q a ω β)
    (pwr_bounded P h (q*h) M N Z j q a ω β)
    hb.1 hb.2


end OGP.Gain.Double
end
end
