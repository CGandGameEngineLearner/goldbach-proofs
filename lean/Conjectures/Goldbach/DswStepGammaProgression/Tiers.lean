import Conjectures.Goldbach.DswStepGammaProgression.Negative

/- Witt -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Orbit
open GammaProg.Freq ArithmeticFunction
variable {p : ℕ} [Fact p.Prime]
variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T U : ℕ → ℤ} {z : ℂ_[p]}
variable {R S : ℝ} {n m : ℕ}

def PeriodicSum (T : ℕ → ℤ) := ∃ u : ℕ → ℤ,
  ∀ k : ℕ, k > 0 → ∑ i ∈ k.divisors, (i:ℤ) * u i = T k

lemma PeriodicSum.orbits (h : integerOrbits T) : PeriodicSum T := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun i => u i,fun k hk => ?_⟩
  rw [hu k hk,← sum_filter]
  have he : k.divisors = (Icc 1 k).filter fun i => i ∣ k := by
    ext i
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun ⟨h,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hk,Nat.le_of_dvd hk h⟩,h⟩,
      fun h => ⟨h.2,hk.ne'⟩⟩
  rw [he]

lemma PeriodicSum.congr (h : PeriodicSum T) (he : ∀ k > 0,T k = U k) : PeriodicSum U := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,fun k hk => (hu k hk).trans (he k hk)⟩

lemma PeriodicSum.mult (h : PeriodicSum T) (c : ℤ) : PeriodicSum (fun k => c * T k) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun i => c * u i,fun k hk => ?_⟩
  dsimp only
  rw [← hu k hk,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma PeriodicSum.sum {I : Type} (r : Finset I) (V : I → ℕ → ℤ)
    (h : ∀ i ∈ r,PeriodicSum (V i)) : PeriodicSum (fun k => ∑ i ∈ r,V i k) := by
  unfold PeriodicSum at h
  choose! u hu using h
  refine ⟨fun k => ∑ i ∈ r,u i k,fun k hk => ?_⟩
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => hu i hi k hk

lemma card_pairs (n : ℕ) : n.divisorsAntidiagonal.card ≤ 2*n.sqrt := by
  let u := Icc 1 n.sqrt
  let f (i : ℕ) := (i,n/i)
  let g (i : ℕ) := (n/i,i)
  have hs : n.divisorsAntidiagonal ⊆ u.image f ∪ u.image g := by
    rintro ⟨i,j⟩ h
    obtain ⟨hij,hne⟩ := Nat.mem_divisorsAntidiagonal.mp h
    change i*j = n at hij
    have hp : 0 < i ∧ 0 < j := by
      apply And.intro <;> apply Nat.pos_of_ne_zero <;> intro h' <;> simp [h',hne.symm] at hij
    have hl : i ≤ n.sqrt ∨ j ≤ n.sqrt := by
      by_contra! h'
      exact (Nat.lt_succ_sqrt n).not_ge ((Nat.mul_le_mul h'.1 h'.2).trans_eq hij)
    rw [mem_union]
    rcases hl with hl|hl
    · exact Or.inl (mem_image.mpr ⟨i,mem_Icc.mpr ⟨hp.1,hl⟩,
        Prod.ext rfl (Nat.div_eq_of_eq_mul_right hp.1 hij.symm)⟩)
    · exact Or.inr (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hp.2,hl⟩,
        Prod.ext (Nat.div_eq_of_eq_mul_left hp.2 hij.symm) rfl⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  have he : u.card = n.sqrt := by simp [u]
  rw [two_mul,← he]
  exact Nat.add_le_add card_image_le card_image_le

lemma periodic_vanish {u : ℕ → ℤ} (hu : ∀ k : ℕ, k > 0 → ∑ i ∈ k.divisors,(i:ℤ)*u i = T k)
    (hb : ∀ i > 0, |T i| ≤ m) (hn : (2*m)^2 < n) : (n:ℤ) * u n = 0 := by
  have hn' : 0 < n := by omega
  have he := sum_eq_iff_sum_mul_moebius_eq.mp hu n hn'
  have hd : |(n:ℤ)*u n| ≤ (n.divisorsAntidiagonal.card:ℤ) * m := by
    rw [← he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    have hk := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have h0 : 0 < x.2 := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hk;omega)
    rw [abs_mul,Int.cast_id]
    exact (mul_le_of_le_one_left (abs_nonneg _) abs_moebius_le_one).trans (hb _ h0)
  have hl : n.divisorsAntidiagonal.card * m < n := by
    have hs := Nat.sqrt_le' n
    have hsq : n.sqrt*(2*m) < n := by
      nlinarith [sq_nonneg ((n.sqrt:ℤ) - 2*m)]
    exact (Nat.mul_le_mul_right m (card_pairs n)).trans_lt (by linarith)
  by_contra hv
  have hh := Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right (n:ℤ) (u n)) hv
  rw [Int.natAbs_natCast] at hh
  have hh' : (n:ℤ) ≤ |(n:ℤ)*u n| := by rw [← Int.natCast_natAbs];exact_mod_cast hh
  exact (not_le.mpr (show (n.divisorsAntidiagonal.card:ℤ) * m < n by exact_mod_cast hl))
    (hh'.trans hd)

lemma PeriodicSum.truncate (h : PeriodicSum T) (hb : ∀ i > 0,|T i| ≤ m) :
    ∃ u : ℕ → ℤ,∀ k > 0, T k =
      ∑ i ∈ Icc 1 ((2*m)^2),if i ∣ k then (i:ℤ) * u i else 0 := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u,fun k hk => ?_⟩
  rw [← hu k hk,← sum_filter]
  symm
  refine sum_subset ?_ ?_
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,hk.ne'⟩
  intro i hi h'
  apply periodic_vanish hu hb
  exact lt_of_not_ge fun hl => h' (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,hl⟩,(Nat.mem_divisors.mp hi).1⟩)

lemma geometric_cycle {ζ : ℂ_[p]} (h : IsPrimitiveRoot ζ n) (k : ℕ) :
    ∑ i ∈ range n,(ζ^i)^k = if n ∣ k then (n:ℂ_[p]) else 0 := by
  simp_rw [← pow_mul,mul_comm _ k,pow_mul]
  split
  · rename_i hk
    simp [(h.pow_eq_one_iff_dvd _).mpr hk]
  rename_i hk
  have hl : ζ^k - 1 ≠ 0 := sub_ne_zero.mpr (mt (h.pow_eq_one_iff_dvd _).mp hk)
  apply mul_right_cancel₀ hl
  rw [geom_sum_mul,← pow_mul,mul_comm k n,pow_mul,h.pow_eq_one,one_pow,sub_self,zero_mul]

lemma cycle_free (hn : 1 ≤ n) (u : ℤ) :
    Sheet p 1 (fun k => if n ∣ k then (n:ℤ) * u else 0) 0 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] n
  refine ⟨fun _ => 0,⟨fun _ _ => rfl,fun _ => by simp⟩,fun z c hz hc hm => ?_⟩
  rw [mul_one] at hm
  have hu (i : ℕ) : ζ^i*c ≠ z := by
    intro he
    have h1 : (z/c)^n = 1 := by
      rw [← he,mul_div_cancel_right₀ _ hc,← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
    have h2 := one_lt_pow₀ hm (NeZero.ne n)
    rw [← norm_pow,h1,norm_one] at h2
    exact lt_irrefl _ h2
  have hf (d : ℕ) :
      Value z (fun j => ∑ i ∈ range n,(d:ℂ_[p]) * (ζ^i*c)^j) 0 := by
    have h := Value.sum (s:=range n) (fun i _ => Value.single hz (ζ^i*c) d)
    simpa only [ite_eq_right (hu _),sum_const_zero] using h
  refine ⟨_,((hf u.toNat).sub (hf (-u).toNat)).congr (fun k _ => ?_),by simp⟩
  have hd : (u.toNat:ℂ_[p]) - (-u).toNat = u := by
    exact_mod_cast (show (u.toNat:ℤ) - (-u).toNat = u by omega)
  simp only [mul_pow,← mul_sum,← sum_mul,← sub_mul,hd,geometric_cycle hζ]
  split <;> push_cast <;> ring

lemma PeriodicSum.bounded (p : ℕ) [Fact p.Prime] (h : PeriodicSum T)
    (hb : ∀ i > 0,|T i| ≤ m) : Sheet p 1 T 0 := by
  obtain ⟨u,hu⟩ := h.truncate hb
  have hv := Sheet.sum (p:=p) (Icc 1 ((2*m)^2)) (v:=fun _ => 0)
    (W:=fun i j => if i ∣ j then (i:ℤ)*u i else 0)
    (fun i hi => cycle_free (mem_Icc.mp hi).1 _)
  rw [sum_const_zero] at hv
  exact hv.congr fun k hk => (hu k hk).symm
end Orbit
end GammaProg
end
end

/- OrbitTail -/
section
noncomputable section
open GammaDwork Finset Function Polynomial GammaProg.RH GammaBezoutAux Equiv
open scoped Classical
namespace GammaProg.Orbit
variable {p b j : ℕ} [Fact p.Prime]
variable {K : Type} [Field K] {I : Type} [Fintype I]

lemma periodic_push (e : K ≃+* FExt p b 1) (hb : 1 ≤ b) (hj : 1 ≤ j)
    {g : K[X]} (hg : g.Monic) (a : K[X]) (n : ℕ) (W : Polynomial (MvPolynomial I K)) :
    PeriodicSum (fun s => push e g a n W (j*s)) := by
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      let P := equations g a W
      refine (show PeriodicSum (fun s => geoCount (fun i => (P i).map e.toRingHom) (j*s))
        from PeriodicSum.orbits (dilated _ hb hj)).congr ?_
      intro s _
      rw [push,signed_zero,test_one _ hg]
      exact (geoCount_congr (s:=j*s) P e.toRingHom
        ((fqSubfieldIncl p b (j*s)).comp e.toRingHom) (RingEquiv.refl _) rfl)
    have h := PeriodicSum.sum (range n) (fun i s => push e g a i (addFactor (n-i) W) (j*s))
      (fun i hi => ih i (mem_range.mp hi) _)
    refine (h.mult (-1)).congr ?_
    intro s _
    simp only [neg_one_mul,push,signed_recurrence (Nat.pos_of_ne_zero hn),test_add]


theorem periodic (e : K ≃+* FExt p b 1) (hb : 1 ≤ b)
    {g : K[X]} (hg : g.Monic) (a : K[X]) (r d : ℕ) :
    PeriodicSum (sequence e r d g a) := by
  simpa only [one_mul] using (show PeriodicSum (fun s => sequence e r d g a (1*s)) from
    periodic_push e hb le_rfl hg a _ _)

theorem small (e : K ≃+* FExt p b 1) {g : K[X]} (hg : g.Monic)
    (a : K[X]) {n d : ℕ} (hd : d ≤ n) (hn : n ≤ g.natDegree) (j : ℕ) :
    |sequence e n d g a j| ≤ n.choose d := by
  let f := (fqSubfieldIncl p b j).comp e.toRingHom
  have hp : |(sequence e n d g a j:ℝ)| ≤ n.choose d := by
    rw [value]
    change |(signedClass n d (g.map f) (a.map f):ℝ)| ≤ _
    rw [actual hd]
    unfold prog
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (n.choose d:ℝ)
      (fun y hy => G_le (mem_filter.mp hy).1 d)).trans ?_
    have hl := fiber_le (hg.map f) (a.map f) n
    rw [natDegree_map,Nat.sub_eq_zero_of_le hn,pow_zero] at hl
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by exact_mod_cast hl)
  exact_mod_cast hp
end GammaProg.Orbit

namespace GammaProg.Labels
open GammaProg.Freq
variable {p b n m d : ℕ} [Fact p.Prime] [NeZero b] {α β : Fin m → Bar p}

theorem outside (h : Regular b 1 α β) (hd : d ≤ n) (hn : n ≤ m) :
    Sheet p 1 (signal b n d 1 α β) 0 := by
  obtain ⟨g,hg,hs,hr,a,_,hv⟩ := h.polys (base p b) (base_card p b) n
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hg
  have hi := Orbit.periodic (RingEquiv.refl _) (NeZero.pos b) hm a n d
  have ht : Orbit.PeriodicSum (signal b n d 1 α β) := by
    apply (hi.mult ((-1)^m * (-1)^d)).congr
    intro j hj
    simp only [signal_eq hs hd hr hv 1 hj,map_one,Units.val_one,one_pow,one_mul]
  refine ht.bounded p (m:=n.choose d) (fun j hj => ?_)
  simp only [signal_eq hs hd hr hv 1 hj,map_one,Units.val_one,one_pow,one_mul,
    abs_mul,abs_pow,abs_neg,abs_one]
  exact Orbit.small _ hm a hd (he.symm ▸ hn) _
end Labels
end GammaProg
end
end

/- Tiers -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable {i k u e : ℕ}

lemma shift_rate (p : ℕ) [Fact p.Prime] (hs : s+2 ≤ i+k) :
    GpFruit.radius p s ≤ (p:ℝ)^i * (GpFruit.Raw.Canonical.rate p ^ k)⁻¹ := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [GpFruit.radius,GpFruit.Raw.Canonical.rate,inv_pow,inv_pow,inv_inv,inv_inv,← pow_add]
  exact pow_le_pow_right₀ hp.le hs

omit [NeZero b] in
lemma shift_scale {T : ℕ → ℤ} {N : ℕ} (h : Sheet p ((GpFruit.Raw.Canonical.rate p ^ k)⁻¹ ^ b) T N)
    (hs : s+2 ≤ i+k) :
    Sheet p (GpFruit.radius p s ^ b) (fun j => (((p^b:ℕ):ℤ)^i)^j * T j) N := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine h.scale _ ?_ ?_
  · push_cast
    exact pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  push_cast
  rw [norm_pow,norm_pow,norm_p_padicComplex,inv_pow,inv_pow,← pow_mul,
    Nat.mul_comm b i,pow_mul,← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_comm _ ((_ ^ i)^b),
    ← mul_pow]
  exact pow_le_pow_left₀ (GpFruit.radius_pos _ _).le (shift_rate p hs) _

variable {W w : ℕ}

def Tier (p b t s d : ℕ) [Fact p.Prime] [NeZero b] (W w : ℕ) :=
  ∀ e ≤ d, ∀ u ≤ s+1, ∀ α β : Fin t → Bar p, Regular b 1 α β →
    Sheet p (GpFruit.radius p u ^ b) (signal b (t+u) e 1 α β) (W * row t e u / w)

def due (t s e i : ℕ) := if i ≤ s+1 then row t e (s+1-i) else 0

lemma Tier.single (h : Tier p b t s d W w) {α β : Fin t → Bar p} (ha : Regular b 1 α β)
    (he : e ≤ d) (hn : e ≤ n) (hi : i+n = t+1+s) :
    Sheet p (GpFruit.radius p s ^ b)
      (fun j => (((p^b:ℕ):ℤ)^i)^j * signal b n e 1 α β j) (W * due t s e i / w) := by
  unfold due
  split
  · rename_i hl
    have h0 := h e he (s+1-i) (by omega) _ _ ha
    rw [show t+(s+1-i) = n by omega,GpFruit.radius] at h0
    exact shift_scale h0 (by omega)
  · rw [Nat.mul_zero,Nat.zero_div]
    have h0 := outside ha hn (by omega : n ≤ t)
    apply shift_scale (k:=0) _ (by omega)
    simpa only [pow_zero,inv_one,one_pow] using h0

lemma Tier.slice (h : Tier p b t s d W w) (ha : Regular b 1 x y)
    (hk : k+d = t+1+s) (hi : i ≤ k) :
    Sheet p (GpFruit.radius p s ^ b) (fun j =>
      (((p^b:ℕ):ℤ)^i)^j * signal b (k-i+d) d 1 (tail x) (advanced x y i) j +
      if d = 0 then 0 else
        (((p^b:ℕ):ℤ)^(i+1))^j * signal b (k-i+(d-1)) (d-1) 1 (tail x)
          (advanced x y (i+1)) j)
      (W * due t s d i / w + if d = 0 then 0 else W * due t s (d-1) (i+1) / w) := by
  have h0 := h.single (i:=i) (n:=k-i+d) (advance_regular ha i) (e:=d)
    le_rfl (by omega) (by omega)
  by_cases hd : d = 0
  · simpa only [ite_eq_left hd,add_zero] using h0
  · simp only [ite_eq_right hd]
    exact h0.add (h.single (advance_regular ha (i+1)) (by omega) (by omega) (by omega))

lemma due_pair (t s d i : ℕ) :
    due t s d i + (if d = 0 then 0 else due t s (d-1) (i+1)) =
      if i ≤ s+1 then row t d (s+1-i) + prior t d (s+1-i) else 0 := by
  cases d with
  | zero =>
    have h (u) : prior t 0 u = 0 := rfl
    simp [due,h]
  | succ d =>
    simp only [due,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    by_cases hi : i ≤ s
    · rw [ite_eq_left (show i ≤ s+1 by omega),ite_eq_left (by omega : i+1 ≤ s+1),
        show s+1-i = (s-i)+1 by omega,show s+1-(i+1) = s-i by omega,prior,ite_eq_left (by omega : i ≤ s+1)]
    by_cases he : i = s+1
    · subst i
      simp [prior]
    rw [ite_eq_right (show ¬i ≤ s+1 by omega),ite_eq_right (by omega : ¬i+1 ≤ s+1),add_zero,ite_eq_right (show ¬i ≤ s+1 by omega)]

lemma due_count (ht : 1 ≤ t) (hd : d < t) (hk : k+d = t+1+s) :
    (∑ i ∈ range (k+1), (due t s d i + if d = 0 then 0 else due t s (d-1) (i+1))) =
      t.choose d * Small.B t s := by
  simp_rw [due_pair]
  rw [← sum_filter]
  have he : (range (k+1)).filter (fun i => i ≤ s+1) = range (s+2) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    omega
  have hr := sum_range_reflect (fun j => row t d j + prior t d j) (s+2)
  simp only [show s+2-1 = s+1 by omega] at hr
  rw [he,hr]
  simpa only [Ranks.bottom,ite_eq_right hd.ne,add_zero] using packet_count ht hd.le s

lemma Tier.packet_bound (hw : 0 < w) (h : Tier p b t s d W w) (ha : Regular b 1 x y)
    (hd : d < t) (hk : k+d = t+1+s) :
    Sheet p (GpFruit.radius p s ^ b) (packet b k d x y) (W * (t.choose d * Small.B t s) / w) := by
  rw [← due_count (by omega : 1 ≤ t) hd hk]
  apply (Sheet.sum (range (k+1)) (fun i hi => h.slice ha hk
    (Nat.le_of_lt_succ (mem_range.mp hi)))).mono
  rw [Nat.le_div_iff_mul_le hw,sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hg : d = 0
  · simp only [ite_eq_left hg,add_zero]
    exact Nat.div_mul_le_self _ _
  simp only [ite_eq_right hg,add_mul,mul_add]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))] {D : ℕ} [NeZero D]
include D in
theorem bounded_negative (hp : 2 ≤ p) (h : Regular b τ x y) (hD : τ^D = 1)
    {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd : d < t) (hn : n = t+1+s)
    (hd₀ : PowerData (signal b n d τ x y) r a c)
    (hw : 0 < w) (hrank : Tier p (b*D) t s d W w)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ W * (t.choose d * Small.B t s) / w := by
  have ht : 1 ≤ Fintype.card (Fin t) := by rw [Fintype.card_fin];omega
  have ha := h.power D
  rw [hD] at ha
  apply negative hp ht h hD hd (by omega) hd₀ _ ι hu hr
  rw [show n - (t+1) = s by omega]
  exact hrank.packet_bound hw ha hd (by omega)
end Labels
end GammaProg
end
end
