import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup017

-- Duality
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Bessel

variable {ι κ : Type*} {s : Finset ι} {r : Finset κ} {w : κ → ℝ} {u : ι → ℝ}
  {v : ι → κ → ℂ} {B : ℝ}

def energy (r : Finset κ) (w : κ → ℝ) (a : κ → ℂ) := ∑ p ∈ r, w p * ‖a p‖^2

def dot (r : Finset κ) (w : κ → ℝ) (a b : κ → ℂ) :=
  ∑ p ∈ r, (w p : ℂ) * a p * b p

lemma energy_id (r : Finset κ) (w : κ → ℝ) (a : κ → ℂ) :
    (energy r w a:ℂ) = dot r w a (fun p => conj (a p)) := by
  simp only [energy,dot,Complex.ofReal_sum,Complex.ofReal_mul,mul_assoc,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma energy_nn (hw : ∀ p ∈ r, 0 ≤ w p) (a : κ → ℂ) : 0 ≤ energy r w a :=
  sum_nonneg fun _ hp => mul_nonneg (hw _ hp) (sq_nonneg _)

lemma energy_norm (hw : ∀ p ∈ r, 0 ≤ w p) (a : κ → ℂ) :
    ‖(energy r w a:ℂ)‖ = energy r w a := by
  rw [Complex.norm_real,Real.norm_of_nonneg (energy_nn hw _)]

lemma dot_sq (hw : ∀ p ∈ r, 0 ≤ w p) (a b : κ → ℂ) :
    ‖dot r w a b‖^2 ≤ energy r w a * energy r w b := by
  let F (a : κ → ℂ) (p : κ) := Real.sqrt (w p)*‖a p‖
  have he (c : κ → ℂ) : ∑ p ∈ r, (F c p)^2 = energy r w c := by
    refine sum_congr rfl fun p hp => ?_
    unfold F
    rw [mul_pow,Real.sq_sqrt (hw _ hp)]
  have hh := sum_mul_sq_le_sq_mul_sq r (F a) (F b)
  rw [he,he] at hh
  apply le_trans _ hh
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le ..).trans ?_) 2
  apply sum_le_sum
  intro p hp
  unfold F
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw _ hp),
    mul_mul_mul_comm,Real.mul_self_sqrt (hw _ hp),mul_assoc]

def dual (s : Finset ι) (u : ι → ℝ) (v : ι → κ → ℂ) (a : ι → ℂ) (p : κ) :=
  ∑ i ∈ s, (u i:ℂ) * conj (a i) * v i p

lemma duality (r : Finset κ) (s : Finset ι) (w : κ → ℝ) (u : ι → ℝ)
    (v : ι → κ → ℂ) (b : κ → ℂ) :
    let a := fun i => dot r w b (v i)
    dot r w b (dual s u v a) = (energy s u a:ℂ) := by
  intro a
  rw [energy_id]
  unfold a dot dual
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun p _ => ?_
  ring
end Bessel

end DM
end

-- Schur
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Bessel

variable {ι κ : Type*} {s : Finset ι} {r : Finset κ} {w : κ → ℝ} {u : ι → ℝ}
  {v : ι → κ → ℂ} {B : ℝ}

def gram (r : Finset κ) (w : κ → ℝ) (v : ι → κ → ℂ) (i j : ι) :=
  dot r w (v i) (fun p => conj (v j p))

lemma symmetric (r : Finset κ) (w : κ → ℝ) (v : ι → κ → ℂ) (i j : ι) :
    ‖gram r w v i j‖ = ‖gram r w v j i‖ := by
  rw [← RCLike.norm_conj (gram r w v i j)]
  congr 1
  simp only [gram,dot,map_sum,map_mul,Complex.conj_ofReal,
    starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma expand (r : Finset κ) (s : Finset ι) (w : κ → ℝ) (u : ι → ℝ)
    (v : ι → κ → ℂ) (a : ι → ℂ) :
    (energy r w (dual s u v a):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (u i:ℂ)*u j*conj (a i)*a j*gram r w v i j := by
  conv_rhs => rw [sum_comm]
  rw [energy_id]
  simp only [gram,dot,dual,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,
    mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun p _ => ?_
  ring

lemma schur {k : ι → ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) (hk : ∀ i j, 0 ≤ k i j)
    (hs : ∀ i j, k i j = k j i) (hB : ∀ i ∈ s, ∑ j ∈ s, u j * k i j ≤ B) (a : ι → ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, u i * u j * ‖a i‖ * ‖a j‖ * k i j ≤ B * energy s u a := by
  let f (i j : ι) := u i * ‖a i‖^2 * (u j * k i j)
  have he : ∑ i ∈ s, ∑ j ∈ s, f i j ≤ B * energy s u a := by
    rw [energy,mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold f
    rw [← mul_sum,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _ hi) (mul_nonneg (hu _ hi) (sq_nonneg _))
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (f i j + f j i)/2 := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      unfold f
      rw [hs j i]
      have hp := mul_nonneg (mul_nonneg (hu i hi) (hu j hj)) (hk i j)
      linear_combination 1/2 * (mul_nonneg hp (sq_nonneg (‖a i‖ - ‖a j‖)))
    _ = ∑ i ∈ s, ∑ j ∈ s, f i j := by
      simp only [← sum_div,sum_add_distrib]
      rw [sum_comm (f := fun i j => f j i)]; ring
    _ ≤ _ := he
end Bessel

end DM
end

-- Bessel
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Bessel

variable {ι κ : Type*} {s : Finset ι} {r : Finset κ} {w : κ → ℝ} {u : ι → ℝ}
  {v : ι → κ → ℂ} {B : ℝ}

lemma dual_bound (hw : ∀ p ∈ r, 0 ≤ w p) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hB : ∀ i ∈ s, ∑ j ∈ s, u j * ‖gram r w v i j‖ ≤ B) (a : ι → ℂ) :
    energy r w (dual s u v a) ≤ B * energy s u a := by
  rw [← energy_norm hw _,expand]
  refine (norm_sum_le ..).trans (le_trans ?_ (schur hu (fun _ _ => norm_nonneg _)
    (symmetric r w v) hB a))
  refine sum_le_sum fun i hi => (norm_sum_le ..).trans ?_
  refine sum_le_sum fun j hj => le_of_eq ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hu i hi),
    Real.norm_of_nonneg (hu j hj),RCLike.norm_conj]

theorem bound (hw : ∀ p ∈ r, 0 ≤ w p) (hu : ∀ i ∈ s, 0 ≤ u i) (hb : 0 ≤ B)
    (hB : ∀ i ∈ s, ∑ j ∈ s, u j * ‖gram r w v i j‖ ≤ B) (b : κ → ℂ) :
    ∑ i ∈ s, u i * ‖dot r w b (v i)‖^2 ≤ energy r w b * B := by
  let a := fun i => dot r w b (v i)
  change energy s u a ≤ _
  by_cases h : 0 < energy s u a
  · have hs := (dot_sq hw b (dual s u v a)).trans
      (mul_le_mul_of_nonneg_left (dual_bound hw hu hB a) (energy_nn hw b))
    have he : dot r w b (dual s u v a) = (energy s u a:ℂ) := duality r s w u v b
    rw [he,energy_norm hu,pow_two,← mul_assoc] at hs
    exact le_of_mul_le_mul_right hs h
  · exact (le_of_not_gt h).trans (mul_nonneg (energy_nn hw b) hb)
end Bessel

end DM
end

-- Buckets
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Bins

variable {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {B : ℝ} {R : ℕ}

def budget (R : ℕ) := 2 + Real.log R
def cap (s : Finset ι) (x w : ι → ℝ) (B : ℝ) : Prop :=
  ∀ a ⊆ s, (∀ i ∈ a, ∀ j ∈ a, |x i - x j| < 1) → ∑ i ∈ a, w i ≤ B

lemma budget_two (R : ℕ) : 2 ≤ budget R := le_add_of_nonneg_right (Real.log_natCast_nonneg _)

lemma cap.sub (h : cap s x w B) {a : Finset ι} (ha : a ⊆ s) : cap a x w B :=
  fun _ hb => h _ (Subset.trans hb ha)

lemma cap.pt (h : cap s x w B) {i : ι} (hi : i ∈ s) : w i ≤ B := by
  simpa using h {i} (singleton_subset_iff.mpr hi) (by simp)

lemma cap.cell (h : cap s x w B) (hx : ∀ i ∈ s, 0 ≤ x i)
    {a : Finset ι} (ha : a ⊆ s) {n : ℕ} (hc : ∀ i ∈ a, ⌊x i⌋₊ = n) :
    ∑ i ∈ a, w i ≤ B := by
  apply h a ha
  intro i hi j hj
  have hi' := Nat.floor_eq_iff (hx i (ha hi)) |>.mp (hc i hi)
  have hj' := Nat.floor_eq_iff (hx j (ha hj)) |>.mp (hc j hj)
  rw [abs_lt]; constructor <;> linarith

lemma cap.near (h : cap s x w B) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hb : 0 ≤ B) (R : ℕ) :
    ∑ i ∈ s with ⌊x i⌋₊ < R, w i/(1+x i) ≤ B*(1 + Real.log R) := by
  let a := s.filter fun i => ⌊x i⌋₊ < R
  have ha : a ⊆ s := filter_subset _ _
  have he (i) (hi : i ∈ a) : ⌊x i⌋₊ ∈ range R := mem_range.mpr (mem_filter.mp hi).2
  have hr : ∑ n ∈ range R, B/((n:ℝ)+1) = B*↑(harmonic R) := by
    unfold harmonic;push_cast
    simp only [mul_sum,div_eq_mul_inv]
  refine le_trans (b := ∑ n ∈ range R, B/((n:ℝ)+1)) ?_
    (hr.le.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) hb))
  rw [← sum_fiberwise_of_maps_to he]
  apply sum_le_sum
  intro n _
  let b := a.filter fun i => ⌊x i⌋₊ = n
  have hc : b ⊆ s := (filter_subset _ _).trans ha
  have hc' (i) (hi : i ∈ b) : ⌊x i⌋₊ = n := (mem_filter.mp hi).2
  refine le_trans (b := (∑ i ∈ b, w i)/(n+1:ℝ)) ?_
    (div_le_div_of_nonneg_right (h.cell hx hc hc') (by positivity))
  rw [sum_div]
  refine sum_le_sum fun i hi => div_le_div_of_nonneg_left (hw _ (hc hi)) (by positivity) ?_
  rw [← hc' _ hi,add_comm (1:ℝ)]
  exact add_le_add_left (Nat.floor_le (hx i (hc hi))) _
end Bins

end DM
end

-- Bins
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Bins

variable {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {B : ℝ} {R : ℕ}

lemma cap.positive (h : cap s x w B) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hb : 0 ≤ B) (hR : s.card ≤ R) (h1 : 0 < R) :
    ∑ i ∈ s, w i/(1+x i) ≤ B*budget R := by
  have hs : 0 < (R:ℝ) := by exact_mod_cast h1
  let a := s.filter fun i => ¬ ⌊x i⌋₊ < R
  have hn (i) (hi : i ∈ a) : w i/(1+x i) ≤ B/R := by
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hi' := hx i hi
    refine (div_le_div_of_nonneg_right (h.pt hi) (by positivity : 0 ≤ 1+x i)).trans
      (div_le_div_of_nonneg_left hb hs ?_)
    linarith [(Nat.le_floor_iff hi').mp (Nat.le_of_not_gt he)]
  have hc : (a.card:ℝ) ≤ R := by exact_mod_cast (card_filter_le s _).trans hR
  have h2 : ∑ i ∈ a, w i/(1+x i) ≤ B := by
    refine (sum_le_card_nsmul _ _ _ hn).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ B/R)).trans_eq (by field_simp)
  rw [← sum_filter_add_sum_filter_not s (fun i => ⌊x i⌋₊ < R)]
  exact (add_le_add (h.near hx hw hb R) h2).trans_eq (by unfold budget;ring)

lemma cap.neg (h : cap s x w B) : cap s (fun i => -x i) w B := by
  intro a ha he
  exact h a ha fun i hi j hj => by simpa only [neg_sub_neg,abs_sub_comm] using he j hj i hi

lemma cap.all (h : cap s x w B) (hw : ∀ i ∈ s, 0 ≤ w i) (hb : 0 ≤ B)
    (hR : s.card ≤ R) (h1 : 0 < R) : ∑ i ∈ s, w i/(1+|x i|) ≤ 2*B*budget R := by
  let a := s.filter fun i => 0 ≤ x i
  let b := s.filter fun i => ¬0 ≤ x i
  have ha : a ⊆ s := filter_subset _ _
  have hn : b ⊆ s := filter_subset _ _
  have hx (i) (hi : i ∈ a) : 0 ≤ x i := (mem_filter.mp hi).2
  have hy (i) (hi : i ∈ b) : x i ≤ 0 := le_of_not_ge (mem_filter.mp hi).2
  have h2 := (h.sub ha).positive hx (fun _ hi => hw _ (ha hi)) hb
    ((card_le_card ha).trans hR) h1
  have h3 := (h.neg.sub hn).positive (fun i hi => neg_nonneg.mpr (hy i hi))
    (fun _ hi => hw _ (hn hi)) hb ((card_le_card hn).trans hR) h1
  rw [← sum_filter_add_sum_filter_not s (fun i => 0 ≤ x i)]
  refine (le_of_eq ?_).trans ((add_le_add h2 h3).trans_eq (by ring))
  exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by rw [abs_of_nonneg (hx i hi)])
    (sum_congr rfl fun i hi => by rw [abs_of_nonpos (hy i hi)])
end Bins

end DM
end

-- Compatible
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
variable {r : ℕ} {a b c : Sound} {p : ℕ}

def same (r : ℕ) (a b : Sound) :=
  ∀ n : ℕ, 0 < n → Rough r n → a.ch (n:ZMod a.q) = b.ch (n:ZMod b.q)

lemma same.symm (h : same r a b) : same r b a := fun n hn hr => (h n hn hr).symm

lemma same.trans (h : same r a b) (g : same r b c) : same r a c :=
  fun n hn hr => (h n hn hr).trans (g n hn hr)

lemma same.of_cross (ha : a.q ≤ r) (hb : b.q ≤ r) (h : (a.cross b).ch = 1) :
    same r a b := by
  intro n hn hr
  have hc := (hr.cop hn a.pos ha).mul_right (hr.cop hn b.pos hb)
  change DirichletCharacter.changeLevel (dvd_mul_right a.q b.q) a.ch *
    (DirichletCharacter.changeLevel (dvd_mul_left b.q a.q) b.ch)⁻¹ = 1 at h
  have he := mul_inv_eq_one.mp h
  rw [← lift_ch (dvd_mul_right _ _) _ hc,← lift_ch (dvd_mul_left _ _) _ hc,he]

lemma same.eq (h : same r a b) (ht : a.t = b.t) (hp : 0 < p) (hr : Rough r p) :
    a.val p = b.val p := by rw [val,val,ht,h p hp hr]

lemma prime_gram (s : Finset ℕ) (ha : a.q ≤ r) (hb : b.q ≤ r)
    (hs : ∀ p ∈ s, p.Prime ∧ r < p) :
    Bessel.gram s (fun p => Real.log p / p) val a b = logKernel (a.cross b) s := by
  apply sum_congr rfl
  intro p hp
  obtain ⟨h,hr⟩ := hs p hp
  have hpr := (rough_prime h).2 hr
  rw [cross_val a b ((hpr.cop h.pos a.pos ha).mul_right (hpr.cop h.pos b.pos hb)),mul_assoc]

def sep {ι : Type*} (r : ℕ) (L : ℝ) (s : Finset ι) (A : ι → Sound) (v : ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → same r (A i) (A j) →
    1 ≤ |L*((A i).t - (A j).t)| ∨ 1 ≤ |v i-v j|

def cost (t : ℝ) := 1 / (1 + |t|)
lemma cost_pos (t : ℝ) : 0 < cost t := by unfold cost; positivity
lemma cost_le_one (t : ℝ) : cost t ≤ 1 :=
  (one_div_le_one_div_of_le zero_lt_one (le_add_of_nonneg_right (abs_nonneg _))).trans_eq
    (one_div_one)
end Sound

end DM
end

-- Packing
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Bins

variable {ι : Type*} {r R : ℕ} {L Y z y E : ℝ} {s : Finset ι} {A : ι → Sound} {v : ι → ℝ}

lemma spacing (v : ι → ℝ) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |v i-v j|) :
    cap s v (fun _ => 1) 1 := by
  intro a ha he
  have ht : a.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    by_contra hn
    exact (he i hi j hj).not_ge (h i (ha hi) j (ha hj) hn)
  simpa using ht

lemma spaced_sum (v : ι → ℝ) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |v i-v j|)
    (hR : s.card ≤ R) (h1 : 0 < R) :
    ∑ i ∈ s, cost (v i) ≤ 2*Bins.budget R := by
  simpa only [cost,mul_one] using
    (spacing v s h).all (fun _ _ => zero_le_one) zero_le_one hR h1

lemma sep.weight (h : sep r L s A v) (hR : s.card ≤ R) (h1 : 0 < R) (a : Sound) :
    cap (s.filter (fun j => same r a (A j))) (fun j => L*(a.t-(A j).t))
      (fun j => cost (v j)) (2*Bins.budget R) := by
  intro b hb hg
  have hsub := hb.trans (filter_subset _ _)
  refine spaced_sum v b ?_ ((card_le_card hsub).trans hR) h1
  intro i hi j hj hn
  have hch := ((mem_filter.mp (hb hi)).2).symm.trans ((mem_filter.mp (hb hj)).2)
  refine (h i (hsub hi) j (hsub hj) hn hch).resolve_left ?_
  apply not_le_of_gt
  rw [show L*((A i).t-(A j).t)=L*(a.t-(A j).t)-L*(a.t-(A i).t) by ring]
  exact hg j hj i hi

lemma sep.total (h : sep r L s A v) (hR : s.card ≤ R) (h1 : 0 < R) (a : Sound) :
    ∑ j ∈ s with same r a (A j), cost (v j) * cost (L*(a.t-(A j).t)) ≤
      4*(Bins.budget R)^2 := by
  have ht := (h.weight hR h1 a).all (fun _ _ => (cost_pos _).le)
    (by linarith [budget_two R]) ((card_filter_le s _).trans hR) h1
  refine (le_of_eq ?_).trans (ht.trans_eq ?_)
  · exact sum_congr rfl fun j _ => by unfold cost;ring
  · ring

lemma sep.row (h : sep r L s A v) (hR : s.card ≤ R) (h1 : 0 < R)
    (a : Sound) (hL : 0 ≤ L) {k : ι → ℝ}
    (hk : ∀ j ∈ s, k j ≤ 1/R +
      if same r a (A j) then 4*L*cost (L*(a.t-(A j).t)) else 0) :
    ∑ j ∈ s, cost (v j) * k j ≤ 1 + 16*L*(Bins.budget R)^2 := by
  have hh (j) (hj : j ∈ s) :
      cost (v j)*k j ≤ 1/R + 4*L *
        (if same r a (A j) then cost (v j) * cost (L*(a.t-(A j).t)) else 0) := by
    refine (mul_le_mul_of_nonneg_left (hk _ hj) (cost_pos _).le).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_of_le_one_left (by positivity) (cost_le_one _)) (le_of_eq ?_)
    split <;> ring
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_filter]
  have hR' : (s.card:ℝ) ≤ R := by exact_mod_cast hR
  refine add_le_add ?_ ((mul_le_mul_of_nonneg_left (h.total hR h1 a)
    (by positivity : 0 ≤ 4*L)).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_right hR' (by positivity : 0 ≤ 1/(R:ℝ))).trans_eq (by field_simp)
end Sound

end DM
end

-- Separation
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Bins

variable {ι : Type*} {r R : ℕ} {L Y z y E : ℝ} {s : Finset ι} {A : ι → Sound} {v : ι → ℝ}

def rangeOK (Y : ℝ) (r : ℕ) (a : Sound) := a.q ≤ r ∧ |a.t| ≤ 32*Y

structure Room (Y L z y : ℝ) (r R : ℕ) : Prop where
  Y_big : 16 ≤ Y
  scale : 1 ≤ L
  order : z ≤ y
  stop : y ≤ Y
  test : (r:ℝ) ≤ z
  small : (r:ℝ)^2 ≤ Y
  width : Real.log (y/z) ≤ L
  pos : 0 < R
  acc : ∃ E : ℝ, allows Y E z ∧ E*(2+Real.log (y/z)) ≤ 1/R

def measure (p : ℕ) := Real.log p / p

lemma measure_nn (p : ℕ) : 0 ≤ measure p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

lemma rangeOK.cross {a b : Sound} (ha : a.rangeOK Y r) (hb : b.rangeOK Y r)
    (h : Room Y L z y r R) : (a.cross b).qualified Y := by
  refine ⟨h.Y_big,?_,?_⟩
  · change ((a.q*b.q:ℕ):ℝ) ≤ Y
    rw [Nat.cast_mul]
    exact le_trans (mul_le_mul (Nat.cast_le.mpr ha.1) (Nat.cast_le.mpr hb.1)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ((sq (r:ℝ)).ge.trans h.small)
  · change |a.t-b.t| ≤ _
    linarith only [abs_sub a.t b.t,ha.2,hb.2]

lemma Room.triv (h : Room Y L z y r R) (c : Sound) :
    ‖logKernel c (band z y)‖ ≤ L + 1/R := by
  obtain ⟨E,he,he'⟩ := h.acc
  refine (norm_sum_le ..).trans (le_trans ?_ ((logKernel_all h.Y_big he h.order h.stop).trans
    (add_le_add h.width he')))
  refine sum_le_sum fun p _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ Real.log p / p from measure_nn p)]
  exact mul_le_of_le_one_right (measure_nn p) (c.bound _)

lemma Room.estimate (h : Room Y L z y r R) (c : Sound) (hc : c.qualified Y) :
    ‖logKernel c (band z y)‖ ≤ 1/R + 4*L*cost (L*c.t) := by
  have hp := zero_lt_one.trans_le h.scale
  unfold cost
  rw [abs_mul,abs_of_pos hp,mul_one_div]
  by_cases ht : L*|c.t| ≤ 1
  · rw [add_comm (1/(R:ℝ))]
    apply (h.triv c).trans
    apply add_le_add_left
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ht' : 0 < |c.t| := pos_of_mul_pos_right (by linarith : 0 < L*|c.t|) hp.le
  obtain ⟨E,he,he'⟩ := h.acc
  refine (logKernel_far hc he h.order h.stop (abs_pos.mp ht')).trans (add_le_add he' ?_)
  rw [div_le_div_iff₀ ht' (by positivity)]
  linarith

lemma Room.gram (h : Room Y L z y r R) {a b : Sound} (ha : a.rangeOK Y r)
    (hb : b.rangeOK Y r) :
    ‖Bessel.gram (band z y) measure val a b‖ ≤ 1/R +
      if same r a b then 4*L*cost (L*(a.t-b.t)) else 0 := by
  have hs (p) (hp : p ∈ band z y) : p.Prime ∧ r < p := by
    have hn := (Nat.cast_nonneg _).trans h.test
    exact ⟨band_prime hp,Nat.cast_lt.mp (h.test.trans_lt
      ((mem_band hn (hn.trans h.order)).mp hp).1.1)⟩
  delta measure
  rw [prime_gram _ ha.1 hb.1 hs]
  split
  · exact h.estimate _ (ha.cross hb h)
  · rename_i hh
    have hn : (a.cross b).ch ≠ 1 := hh ∘ same.of_cross ha.1 hb.1
    obtain ⟨E,he,he'⟩ := h.acc
    rw [add_zero]
    exact (logKernel_no (ha.cross hb h) he h.order h.stop hn).trans he'
end Sound

end DM
end

-- Moments
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Bins

variable {ι : Type*} {r R : ℕ} {L Y z y E : ℝ} {s : Finset ι} {A : ι → Sound} {v : ι → ℝ}

def poly (P : Finset ℕ) (F : ℕ → ℝ) (a : Sound) :=
  ∑ p ∈ P, (F p : ℂ) * a.val p / p

def input (F : ℕ → ℝ) (p : ℕ) : ℂ := F p / (Real.log p:ℂ)

lemma log_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

lemma input_eq (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (F : ℕ → ℝ) (a : Sound) :
    Bessel.dot P measure (input F) a.val = poly P F a := by
  refine sum_congr rfl fun p hh => ?_
  have h0 := (hp p hh).pos
  have h1 := log_pos (hp p hh)
  rw [measure,input,Complex.ofReal_div,Complex.ofReal_natCast]
  have hn : (Real.log p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
  field_simp

def invs (P : Finset ℕ) := ∑ p ∈ P, 1/(p:ℝ)
lemma invs_nn (P : Finset ℕ) : 0 ≤ invs P := sum_nonneg fun _ _ => by positivity

lemma input_norm (hz : 1 < z) (F : ℕ → ℝ) (hf : ∀ p ∈ band z y, |F p| ≤ 4) :
    Bessel.energy (band z y) measure (input F) ≤ 16*invs (band z y)/Real.log z := by
  have hx := Real.log_pos hz
  rw [Bessel.energy,invs,mul_sum,sum_div]
  refine sum_le_sum fun p hp => ?_
  have h0 := (band_prime hp).pos
  have h1 := log_pos (band_prime hp)
  have hu : Real.log z ≤ Real.log p :=
    Real.log_le_log (zero_lt_one.trans hz)
      (Nat.floor_lt (zero_le_one.trans hz.le) |>.mp (mem_Ioc.mp (mem_filter.mp hp).1).1).le
  rw [measure,input,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg h1.le,Real.norm_eq_abs]
  calc
    _ = |F p|^2 * (1/(p:ℝ)) / Real.log p := by field_simp
    _ ≤ _ := by
      have hs : |F p|^2 ≤ 16 := (pow_le_pow_left₀ (abs_nonneg _) (hf p hp) 2).trans_eq (by norm_num)
      gcongr

lemma Room.bessel (h : Room Y L z y r R) (hz : 1 < z) (hs : sep r L s A v)
    (hs' : s.card ≤ R) (ha : ∀ i ∈ s, (A i).rangeOK Y r)
    (F : ℕ → ℝ) (hf : ∀ p ∈ band z y, |F p| ≤ 4) :
    ∑ i ∈ s, cost (v i)*‖poly (band z y) F (A i)‖^2 ≤
      16*invs (band z y)/Real.log z * (1 + 16*L*(Bins.budget R)^2) := by
  have hL := zero_le_one.trans h.scale
  have hn : 0 ≤ 1 + 16*L*(Bins.budget R)^2 := by positivity
  have hr (i) (hi : i ∈ s) :
      ∑ j ∈ s, cost (v j) * ‖Bessel.gram (band z y) measure (fun i => (A i).val) i j‖ ≤
        1 + 16*L*(Bins.budget R)^2 :=
    hs.row hs' h.pos _ hL (fun j hj => h.gram (ha _ hi) (ha _ hj))
  have he := Bessel.bound (fun _ _ => measure_nn _) (fun _ _ => (cost_pos _).le) hn hr (input F)
  simp_rw [input_eq _ (fun _ hp => band_prime hp) F] at he
  exact he.trans (mul_le_mul_of_nonneg_right (input_norm hz F hf) hn)
end Sound

end DM
end

-- Minorant
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sixth
def G (x : ℝ) := 2*(1+x)*(4*x^2-1)^2

lemma rec (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    (z^(n+2)).re = 2*z.re*(z^(n+1)).re-(z^n).re := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz];norm_num
  have he : (z + conj z) * z^(n+1) = z^(n+2)+z^n := by
    rw [pow_succ,pow_succ,add_mul,show conj z * (z^n*z) = z^n * (z*conj z) by ring,h]
    ring
  have hi := congrArg Complex.re he
  rw [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.add_re] at hi
  linarith

lemma expansion (z : ℂ) (hz : ‖z‖ = 1) :
    G z.re = 6 + 2*(5*z.re+4*(z^2).re+3*(z^3).re+2*(z^4).re+(z^5).re) := by
  have h2 := rec z hz 0
  have h3 := rec z hz 1
  have h4 := rec z hz 2
  have h5 := rec z hz 3
  norm_num only [Nat.reduceAdd,pow_one,pow_zero,Complex.one_re] at h2 h3 h4 h5
  rw [h5,h4,h3,h2,G]
  ring

lemma envelope (x : ℝ) (hx : -1 ≤ x) :
    0 ≤ G x ∧ 36 - 210*(1-x) ≤ G x := by
  have ha : 0 ≤ 1+x := by linarith
  unfold G
  refine ⟨by positivity,?_⟩
  have hh : 0 ≤ (1-x)^2 * (32*(1+x)^3 + 48*(1+x) + 96) := by positivity
  linarith only [hh]

lemma point (z : ℂ) (hz : ‖z‖ = 1) {w : ℝ} (hw : 0 ≤ w) (hf : w ≤ 4) :
    210*(w*z.re) ≤ 174*w+24 + 8*(5*z.re+4*(z^2).re+3*(z^3).re+2*(z^4).re+(z^5).re) := by
  have hu := envelope z.re (by linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)).1])
  have he := (mul_le_mul_of_nonneg_left hu.2 hw).trans (mul_le_mul_of_nonneg_right hf hu.1)
  rw [expansion z hz] at he
  linarith only [he]
end Sixth

end DM
end
