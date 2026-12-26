import Conjectures.Goldbach.Ogp06ModelDivisor.Euler.Box

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


def Resolves (S : Finset ℕ) (A : ℕ → ℕ → ℝ) (W V : ℕ → ℝ) :=
  ∀ n, 0 < n → V n = W n * divsum S A n

lemma resolve_model (h : Weight W) (hs : PrimeSet S) :
    Resolves S (modelCoeff W) plain (model S W) := by
  intro n hn
  rw [plain,one_mul,expand_model h hs hn]

lemma resolve_without (W : ℕ → ℝ) (hs : PrimeSet S) : Resolves S excludeCoeff W (without S W) :=
  fun _ hn => expand_without W hs hn

def both (P : ℕ → Prop) (d n : ℕ) := P n ∧ d ∣ n

def segment (S : Finset ℕ) (A : ℕ → ℕ → ℝ) (W : ℕ → ℝ)
    (P : ℕ → Prop) (Y X : ℝ) :=
  ∑ d ∈ short S Y, profile S A d * normSum (mask (both P d) W) X

lemma Resolves.term (h : Resolves S A W V) (P : ℕ → Prop) (hy : 0 ≤ Y) (hn : 0 < n)
    (hn' : (n:ℝ) ≤ Y) :
    mask P V n = ∑ d ∈ short S Y, profile S A d * mask (both P d) W n := by
  by_cases hp : P n
  · have he : divisors S n = (short S Y).filter fun d => d ∣ n := by
      ext d
      simp only [divisors,mem_filter,Nat.mem_divisors,short_mem hy]
      exact ⟨fun h => ⟨⟨h.2,(Nat.cast_le.mpr (Nat.le_of_dvd hn h.1.1)).trans hn'⟩,h.1.1⟩,
        fun h => ⟨⟨h.2,hn.ne'⟩,h.1.1⟩⟩
    rw [mask,ite_eq_left hp,h n hn,divsum,he,sum_filter,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : d ∣ n <;> simp [mask,both,hp,hd,mul_comm]
  simp [mask,both,hp]

lemma Resolves.sum (h : Resolves S A W V) (P : ℕ → Prop) (hx : 0 ≤ X) (hy : X ≤ Y) :
    normSum (mask P V) X = segment S A W P Y X := by
  have he (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) := h.term P (hx.trans hy) (mem_Icc.mp hn).1
    (((Nat.le_floor_iff hx).mp (mem_Icc.mp hn).2).trans hy)
  rw [normSum,sum_congr rfl he,sum_comm,sum_div,segment]
  exact sum_congr rfl fun d _ => by rw [normSum,← mul_sum,mul_div_assoc]

lemma Multiple.bound (h : Multiple S W B C) (P : ℕ → Prop) (hx : 0 < X)
    (hd : smooth S d) : |normSum (mask (both P d) W) X| ≤ B * price C S d := by
  have hn (n : ℕ) : 0 ≤ mask (both P d) W n := by
    rw [mask];split
    · exact h.nn n
    exact le_rfl
  rw [abs_of_nonneg (normSum_nn hn _ hx.le)]
  refine le_trans ?_ (h.cost d hd X hx)
  refine normSum_mono (fun n _ => ?_) hx.le
  by_cases hp : P n
  · by_cases hh : d ∣ n <;> simp [mask,both,hp,hh]
  by_cases hd : d ∣ n <;> simp [mask,both,hp,hd,h.nn]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


lemma short_mono (S : Finset ℕ) (hx : 0 ≤ X) (h : X ≤ Y) : short S X ⊆ short S Y :=
  fun _ hd => (short_mem (hx.trans h)).mpr
    ⟨((short_mem hx).mp hd).1,((short_mem hx).mp hd).2.trans h⟩

lemma Resolves.approx (h : Resolves S A W V) (hc : Multiple S W B C)
    (hD : Rankin S A C t D) (ht : 0 ≤ t) (P : ℕ → Prop) (hy : 0 < Y) (hx : 0 < X) :
    |normSum (mask P V) X - segment S A W P Y X| ≤ B * (D/Y^t) := by
  let U := short S (max X Y) \ short S Y
  have hz : 0 ≤ max X Y := hx.le.trans (le_max_left ..)
  have hU (d) (hd : d ∈ U) : smooth S d :=
    ((short_mem hz).mp (mem_sdiff.mp hd).1).1
  have hU' (d) (hd : d ∈ U) : Y ≤ (d:ℝ) := le_of_not_ge fun he =>
    (mem_sdiff.mp hd).2 ((short_mem hy.le).mpr ⟨hU d hd,he⟩)
  rw [h.sum P hx.le (le_max_left X Y),segment,segment,
    ← sum_sdiff_eq_sub (short_mono S hy.le (le_max_right X Y))]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hD.tail (zero_le_one.trans hc.one) ht hy hU hU') hc.pos)
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hc.bound P hx (hU d hd)) (abs_nonneg _)

def Controlled (W : ℕ → ℝ) (C R X : ℝ) : Prop := ∀ q : ℕ, 0 < q → (q:ℝ) ≤ R^2 →
  ∀ b, |ap W q b X - masses W q b| ≤ C/R^5

lemma Accurate.control (h : Accurate N k a C (R^5)) (hn : (N:ℝ) ≤ R) (hr : 0 ≤ R)
    (hx : (R^5)^(height k) ≤ X) : Controlled (wt k a) C R X := by
  intro q hq hq' b
  refine h X hx q hq ?_ b
  push_cast
  calc
    _ ≤ R^2*(R*R^2) := by gcongr
    _ = _ := by ring

lemma plain_control (hr : 0 < R) (hx : R^5 ≤ X) : Controlled plain 3 R X := by
  intro q hq _ b
  rw [masses,(plain_limit hq b).id]
  exact (plain_ap hq ((by positivity : 0 < R^5).trans_le hx) b).trans
    (by gcongr)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


lemma Cycle.both (h : Cycle q P) (d : ℕ) : Cycle (q*d) (OGP.Model.both P d) := by
  apply (h.widen (dvd_mul_right q d)).and
  intro m n e
  have ee := e.of_dvd (dvd_mul_left d q)
  simp only [← Nat.modEq_zero_iff_dvd]
  exact propext ⟨fun e' => ee.symm.trans e',fun e' => ee.trans e'⟩

lemma normSum_masks (h : Cycle q P) (hq : 0 < q) (W : ℕ → ℝ) (X : ℝ) :
    normSum (mask P W) X = ∑ b ∈ (range q).filter P, ap W q b X := by
  unfold ap normSum
  simp_rw [mask_decomp h hq W]
  rw [sum_comm,sum_div]

lemma Controlled.diff (h : Controlled W E R X) (g : Controlled W E R Y) (he : 0 ≤ E)
    (hr : 0 < R) (hq : 0 < q) (hqr : (q:ℝ) ≤ R^2) (hP : Cycle q P) :
    |normSum (mask P W) X - normSum (mask P W) Y| ≤ 2*E/R^3 := by
  rw [normSum_masks hP hq,normSum_masks hP hq,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hc : ((range q).filter P).card ≤ q := (card_filter_le _ _).trans_eq (card_range q)
  calc
    _ ≤ ∑ _b ∈ (range q).filter P, (E/R^5+E/R^5) := by
      refine sum_le_sum fun b _ => ?_
      refine (abs_sub_le (ap W q b X) (masses W q b) _).trans ?_
      rw [abs_sub_comm (masses W q b)]
      exact add_le_add (h q hq hqr b) (g q hq hqr b)
    _ ≤ R^2 * (E/R^5+E/R^5) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans hqr) (by positivity)
    _ = _ := by field_simp;ring

lemma Controlled.compare (h : Controlled W E R X) (g : Controlled W E R Y) (he : 0 ≤ E)
    (hr : 1 ≤ R) (hq : 0 < q) (hqr : (q:ℝ) ≤ R) (hP : Cycle q P) (hc : 1 ≤ C)
    (hD : Rankin S A C t D) (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 ≤ D) :
    |segment S A W P R X - segment S A W P R Y| ≤ 2*D*E/R^t := by
  have hr' := zero_lt_one.trans_le hr
  rw [segment,segment,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ (∑ d ∈ short S R, |profile S A d|) * (2*E/R^3) := by
      rw [sum_mul]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hs,hd⟩ := (short_mem hr'.le).mp hd
      rw [← mul_sub,abs_mul]
      refine mul_le_mul_of_nonneg_left (h.diff g he hr' (Nat.mul_pos hq hs.1) ?_
        (hP.both d)) (abs_nonneg _)
      rw [Nat.cast_mul,sq]
      gcongr
    _ ≤ (D*R)*(2*E/R^3) := mul_le_mul_of_nonneg_right (hD.l1 hc ht hr'.le) (by positivity)
    _ = 2*D*E/R^(2:ℝ) := by rw [Real.rpow_two];field_simp
    _ ≤ _ := by gcongr;linarith

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


def Beyond (W : ℕ → ℝ) (E R Z : ℝ) := ∀ X ≥ Z, Controlled W E R X

lemma Resolves.rate (h : Resolves S A W V) (hc : Multiple S W B C)
    (hD : Rankin S A C t D) (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 ≤ D)
    (he : 0 ≤ E) (g : Beyond W E R Z) (hr : 1 ≤ R) (hz : 0 < Z)
    (hq : 0 < q) (hqr : (q:ℝ) ≤ R) (hP : Cycle q P)
    {m : ℝ} (hm : HasMean (mask P V) m) (hx : Z ≤ X) :
    |normSum (mask P V) X - m| ≤ 2*(B+E)*D/R^t := by
  have hr' := zero_lt_one.trans_le hr
  refine le_of_tendsto (Tendsto.abs (Tendsto.const_sub (normSum (mask P V) X) hm)) ?_
  filter_upwards [eventually_ge_atTop Z] with Y hy
  have h₁ := h.approx hc hD ht P hr' (hz.trans_le hx)
  have h₂ := (g X hx).compare (g Y hy) he hr hq hqr hP hc.one hD ht ht' hd
  have h₃ := h.approx hc hD ht P hr' (hz.trans_le hy)
  rw [abs_sub_comm] at h₃
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁
    ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃))).trans_eq ?_)
  ring

def cutoff (k : ℕ) (R : ℝ) := (R^5)^(height k)

lemma cutoff_ge (k : ℕ) (hr : 1 ≤ R) : R^5 ≤ cutoff k R :=
  le_self_pow₀ (one_le_pow₀ hr) (by simp [height])

lemma cutoff_pos (k : ℕ) (hr : 0 < R) : 0 < cutoff k R := by unfold cutoff;positivity

lemma beyond_plain (k : ℕ) (hr : 1 ≤ R) : Beyond plain 3 R (cutoff k R) :=
  fun _ hx => plain_control (zero_lt_one.trans_le hr) ((cutoff_ge k hr).trans hx)

lemma beyond_form (f : Form N k χ a) (hn : ¬ CM a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, Beyond (wt k a) C R (cutoff k R) := by
  obtain ⟨C,hC,h⟩ := sharp f hn
  refine ⟨C,hC,?_⟩
  have ht : Tendsto (fun R : ℝ => R^5) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually h,eventually_ge_atTop (N:ℝ)] with R hR hr X hx
  exact hR.control hr ((Nat.cast_nonneg _).trans hr) hx

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


lemma ap_res (W : ℕ → ℝ) (q b : ℕ) (X : ℝ) :
    ap W q b X = normSum (mask (res q b) W) X := by rw [ap,part_res]

lemma ap_sub {c x y m L U : ℝ} (h : |x - c*m| ≤ L) (g : |y - m| ≤ U) :
    |x - c*y| ≤ L + |c| * U := by
  refine (abs_sub_le _ (c*m) _).trans (add_le_add h ?_)
  rw [← mul_sub,abs_mul,abs_sub_comm m]
  exact mul_le_mul_of_nonneg_left g (abs_nonneg c)

def LinkedRate (W : ℕ → ℝ) (S T : Finset ℕ) (X R E : ℝ) :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ R → q.primeFactors ⊆ S → ∀ b,
  |ap (without T W) q b X - ratioAt W S T * ap (model S W) q b X| ≤ E

theorem bridge (f : Form N k χ a) (hn : ¬ CM a)
    (hb : ∀ X : ℝ, 0 < X → normSum (wt k a) X ≤ B) (hb' : 0 ≤ B)
    (g : Beyond (wt k a) E R (cutoff k R)) (he : 0 ≤ E)
    (hr : 1 ≤ R) (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 ≤ D)
    (hs : PrimeSet S) (hT : ∀ p ∈ T, Good (wt k a) p) (hst : Disjoint S T)
    (h₁ : Rankin S (modelCoeff (wt k a)) 1 t D) (h₂ : Rankin T excludeCoeff 8 t D)
    (hx : cutoff k R ≤ X) :
    LinkedRate (wt k a) S T X R ((2*(B+E)+8*|ratioAt (wt k a) S T|)*D/R^t) := by
  have hz := cutoff_pos k (zero_lt_one.trans_le hr)
  have hT' : PrimeSet T := fun _ hp => (hT _ hp).1
  intro q hq hq' hv b
  have hc := cycle_res q b
  obtain ⟨m,hm,hm'⟩ := (model_linked f hn hs hT' hst hq hv).law _ hc
  have hL := (resolve_without _ hT').rate (multiple_good f.weights hb hb' hT)
    h₂ ht ht' hd he g hr hz hq hq' hc hm hx
  have hR := (resolve_model f.weights hs).rate (plain_multiple S)
    h₁ ht ht' hd (by norm_num) (beyond_plain k hr) hr hz hq hq' hc hm' hx
  rw [ap_res,ap_res]
  exact (ap_sub hL hR).trans_eq (by ring)

lemma good_eventual (f : Form N k χ a) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Good (wt k a) p := by
  obtain ⟨P,hP⟩ := f.ramanujan
  filter_upwards [eventually_ge_atTop P,eventually_ge_atTop 8] with p h h' hp
  exact ⟨hp,h',hP _ h hp⟩

end OGP.Model
end
end
