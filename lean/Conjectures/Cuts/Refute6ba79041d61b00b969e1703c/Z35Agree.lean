import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z34Schedule

section PartAgree
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical

def Same (M : ℕ) (P Q : PS) := ∀ n ≤ M, PowerSeries.coeff n P = PowerSeries.coeff n Q

namespace Same
variable {M N : ℕ} {P Q R T : PS}

lemma refl (M : ℕ) (P : PS) : Same M P P := fun _ _ => rfl
lemma of_eq (M : ℕ) (h : P = Q) : Same M P Q := h ▸ refl M _
lemma symm (h : Same M P Q) : Same M Q P := fun n hn => (h n hn).symm
lemma trans (h : Same M P Q) (g : Same M Q R) : Same M P R :=
  fun n hn => (h n hn).trans (g n hn)
lemma mono (h : Same M P Q) (hn : N ≤ M) : Same N P Q := fun _ hi => h _ (hi.trans hn)
lemma const (h : Same M P Q) : constantCoeff P = constantCoeff Q := by
  rw [←coeff_zero_eq_constantCoeff];exact h 0 (Nat.zero_le _)

lemma add (h : Same M P Q) (g : Same M R T) : Same M (P+R) (Q+T) := by
  intro n hn;rw [map_add,map_add,h n hn,g n hn]
lemma neg (h : Same M P Q) : Same M (-P) (-Q) := by
  intro n hn;rw [map_neg,map_neg,h n hn]
lemma sub (h : Same M P Q) (g : Same M R T) : Same M (P-R) (Q-T) := by
  intro n hn;rw [map_sub,map_sub,h n hn,g n hn]
lemma mul (h : Same M P Q) (g : Same M R T) : Same M (P*R) (Q*T) := by
  intro n hn;rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have := HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h p.1 (by omega),g p.2 (by omega)]
lemma pow (h : Same M P Q) (n : ℕ) : Same M (P^n) (Q^n) := by
  induction n with
  | zero => simp [Same]
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h
lemma ex (h : Same M P Q) (hz : constantCoeff P = 0) : Same M (ex P) (ex Q) := by
  intro n hn
  rw [Shape.ex,Shape.ex,subst_short hz _ hn,subst_short (h.const.symm.trans hz) _ hn]
  exact sum_congr rfl fun d _ => by rw [h.pow d n hn]

lemma sum {ι : Type} (s : Finset ι) (p q : ι → PS) (h : ∀ i ∈ s, Same M (p i) (q i)) :
    Same M (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  intro n hn;rw [map_sum,map_sum];exact sum_congr rfl fun i hi => h i hi n hn
lemma prod {ι : Type} (s : Finset ι) (p q : ι → PS) (h : ∀ i ∈ s, Same M (p i) (q i)) :
    Same M (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simp [Same]
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma clipped (h : Same M P Q) (hn : N ≤ M) : clip N P = clip N Q :=
  sum_congr rfl fun i hi => h i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hn)
lemma read (h : Same M P Q) (ψ : Wave) : probePS M P ψ = probePS M Q ψ := by
  rw [probePS,probePS,h.clipped le_rfl]
end Same

def crop (M : ℕ) (P : PS) := ∑ i : Fin M, mon (i.val+1) (PowerSeries.coeff (i.val+1) P)

lemma crop_same (M : ℕ) (P : PS) (hz : constantCoeff P = 0) : Same M (crop M P) P := by
  intro n hn
  rw [crop,map_sum]
  rcases n with _|n
  · rw [coeff_zero_eq_constantCoeff,hz]
    exact sum_eq_zero fun i _ => mon_const (Nat.succ_ne_zero _) _
  let i : Fin M := ⟨n,hn⟩
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [read_mon,ite_eq_left rfl]
  · intro j _ hj;rw [read_mon,ite_eq_right (by intro he;exact hj (Fin.ext (Nat.succ.inj he.symm)))]

lemma Stage.lift_same {K k M : ℕ} {ω : Pick K} (h : Stage k ω) {P Q : PS} (he : Same M P Q) :
    Same M (h.liftP P) (h.liftP Q) := by
  intro n hn
  by_cases hd : tick K ∣ n
  · obtain ⟨j,hj⟩ := hd
    rw [hj,mul_comm,←show age K j = j*tick K from rfl,h.lift_read,h.lift_read]
    exact he j ((Nat.le_mul_of_pos_left _ h.toScale.pos).trans (hj ▸ hn))
  rw [h.lift_other _ hd,h.lift_other _ hd]
end Shape
end
end PartAgree

section PartAssembly
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical
variable {M K k : ℕ} {ω : Pick K}

lemma mon_add (n : ℕ) (f g : Wave) : mon n (f+g) = mon n f + mon n g := by
  rw [mon,mon,mon,map_add,add_mul]
lemma mon_sub (n : ℕ) (f g : Wave) : mon n (f-g) = mon n f - mon n g := by
  rw [mon,mon,mon,map_sub,sub_mul]
lemma mon_sum {ι : Type} (n : ℕ) (s : Finset ι) (f : ι → Wave) :
    mon n (∑ i ∈ s, f i) = ∑ i ∈ s, mon n (f i) := by
  simp only [mon,map_sum,sum_mul]

def boost (ω : Pick K) := mon (age K 2) (upSquare ω)

namespace Stage
def tune (h : Stage k ω) (M : ℕ) : PS :=
  ∑ i : Fin M, mon (age K (i.val+1)) (h.issue (Nat.succ_pos i.val)).signal
def fume (h : Stage k ω) (M : ℕ) : PS :=
  ∑ i : Fin M, mon (age K (i.val+1)) (h.residual (Nat.succ_pos i.val))
def basic (h : Stage k ω) := h.liftP (coreP k ω) * h.liftP (meanP K k)
def rawModel (h : Stage k ω) (M : ℕ) := h.basic * ex (boost ω) * ex (h.tune M)

lemma fume_cost (h : Stage k ω) (hRH : RiemannHypothesis) (M : ℕ) :
    Budgeted (2*rent (tick K)) (h.fume M) :=
  (Budgeted.sum univ _ _ fun i _ => (h.residue hRH (Nat.succ_pos i.val)).mon).mono (stage_rent h M)
lemma tune_clear (h : Stage k ω) (M : ℕ) : constantCoeff (h.tune M) = 0 := by
  rw [tune,map_sum]; exact sum_eq_zero fun i _ => mon_const (h.age_pos (Nat.succ_pos i.val)).ne' _
lemma boost_clear (h : Stage k ω) : constantCoeff (boost ω) = 0 :=
  mon_const (h.age_pos (by decide : 0 < 2)).ne' _
lemma boost_eq (hM : 2 ≤ M) (ω : Pick K) :
    (∑ i : Fin M, mon (age K (i.val+1)) (plusSq ω (i.val+1))) = boost ω := by
  let u : Fin M := ⟨1,hM⟩
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · rw [plusSq,ite_eq_left rfl];rfl
  · intro i _ hi
    rw [plusSq,ite_eq_right (by intro h;exact hi (Fin.ext (Nat.succ.inj h))),mon,map_zero,zero_mul]

lemma fume_eq (h : Stage k ω) (hM : 2 ≤ M) :
    h.fume M = (h.tune M + boost ω) - h.liftP (crop M (correctP k (gate K) ω)) := by
  rw [fume,tune,←boost_eq hM,crop,map_sum,←sum_add_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [residual,mon_sub,mon_add,h.lift_mon]

lemma fume_same (h : Stage k ω) (hM : 2 ≤ M) :
    Same M (boost ω + h.tune M) (h.liftP (correctP k (gate K) ω) + h.fume M) := by
  rw [h.fume_eq hM]
  have he := h.lift_same (crop_same M _ (correctP_const k (gate K) ω))
  apply Same.trans _ (he.add (Same.refl M _))
  apply Same.of_eq;ring

lemma raw_same (h : Stage k ω) (hM : 2 ≤ M) :
    Same M (h.rawModel M) (h.primary * ex (h.fume M)) := by
  have he := (h.fume_same hM).ex (by rw [map_add,h.boost_clear,h.tune_clear,add_zero])
  have hz : constantCoeff (h.fume M) = 0 := by
    rw [fume,map_sum]
    exact sum_eq_zero fun i _ => mon_const (h.age_pos (Nat.succ_pos i.val)).ne' _
  have hc : constantCoeff (h.liftP (correctP k (gate K) ω)) = 0 := by
    rw [h.lift_const,correctP_const]
  rw [ex_add h.boost_clear (h.tune_clear M),ex_add hc hz,←h.lift_ex (correctP_const ..)] at he
  rw [rawModel,mul_assoc]
  apply ((Same.refl _ _).mul he).trans
  apply Same.of_eq
  rw [primary,front,←cancel_identity,basic,map_mul,map_mul]
  ring
end Stage
end Shape
end
end PartAssembly

section PartModel
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical

namespace Plan
variable (a : Plan) {M : ℕ}

def sumFume (B M : ℕ) := ∑ k ∈ range B, (a.block k).h.fume M
def model (B M : ℕ) := a.body B * ex (a.sumFume B M)
def rawModel (B M : ℕ) := ∏ k ∈ range B, (a.block k).h.rawModel M

lemma sumFume_cost (hRH : RiemannHypothesis) (B M : ℕ) :
    Budgeted dust (a.sumFume B M) := by
  apply (Budgeted.sum (range B) (fun k => (a.block k).h.fume M)
    _ (fun k _ => (a.block k).h.fume_cost hRH M)).mono
  rw [←mul_sum]
  have hd := a.rent_sum B
  unfold Block.d at hd
  linarith [dust_pos]

theorem model_count (hRH : RiemannHypothesis) (B M : ℕ) :
    Accurate firstCost (a.model B M) := a.count hRH (a.sumFume_cost hRH B M).cloud B

lemma raw_same (hRH : RiemannHypothesis) (B : ℕ) (hM : 2 ≤ M) :
    Same M (a.rawModel B M) (a.model B M) := by
  rw [rawModel,model,sumFume,ex_sum _ _ (fun k _ => ((a.block k).h.fume_cost hRH M).clear),
    body,←prod_mul_distrib]
  exact Same.prod _ _ _ fun k _ => (a.block k).h.raw_same hM

def baseModel (B : ℕ) := ∏ k ∈ range B, ((a.block k).h.basic * ex (boost (a.block k).ω))
def tune (B M : ℕ) := ∑ k ∈ range B, (a.block k).h.tune M

lemma raw_model_eq (B M : ℕ) :
    a.rawModel B M = a.baseModel B * ex (a.tune B M) := by
  rw [baseModel,tune,ex_sum _ _ (fun k _ => (a.block k).h.tune_clear M),←prod_mul_distrib]
  rfl
end Plan
end Shape
end
end PartModel
