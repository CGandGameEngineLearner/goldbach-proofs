import Conjectures.Goldbach.DswStepGammaProgression.CanonicalCycle
import Conjectures.Goldbach.DswStepGammaProgression.GPSingleRow

/- Bounds for the change of variables in one row. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric Equiv
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical

variable {p t n m : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {x y : Index B J} {l : B} {j : Option J}
variable {V W : Op p (Index B J)} {d e : ℤ}

def depth (x : Index B J) : ℤ := (degX x : ℤ) - mass x

def ticket (p : ℕ) (d : ℤ) (x y : Index B J) : ℝ :=
  if depth y ≤ depth x + d then rate p ^ (mass y - mass x) else 0

lemma ticket_pos (p : ℕ) [Fact p.Prime] (d : ℤ) (x y : Index B J) : 0 ≤ ticket p d x y := by
  unfold ticket
  split
  · exact pow_nonneg (rate_pos p).le _
  exact le_rfl

lemma ticket_mul (p : ℕ) [Fact p.Prime] (x y z : Index B J) (d e : ℤ) :
    ticket p d x y * ticket p e y z ≤ ticket p (d+e) x z := by
  by_cases hd : depth y ≤ depth x + d
  · by_cases he : depth z ≤ depth y + e
    · rw [ticket,ite_eq_left hd,ticket,ite_eq_left he,ticket,ite_eq_left (by omega),← pow_add]
      exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)
    rw [ticket,ticket,ite_eq_right he,mul_zero]
    exact ticket_pos _ _ _ _
  rw [ticket,ite_eq_right hd,zero_mul]
  exact ticket_pos _ _ _ _

def Preserves (d : ℤ) (V : Op p (Index B J)) :=
  ∀ x y, ‖V (basis p x) y‖ ≤ ticket p d x y

lemma op_bound_basis {I K : Type} (A : Space p I →L[ℂ_[p]] Space p K) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i, ‖A (basis p i)‖ ≤ r) : ‖A‖ ≤ r := by
  have h (i) : ‖A (basis p i)‖ ≤ r * PosReal.one.val := by simpa using ha i
  let T : Space p I →L[ℂ_[p]] Space p K :=
    WeightedC0.mkCLM (fun i => A (basis p i)) r hr h
  have he : A = T := by
    apply eq_points
    intro i
    change A (pt _ i) = T (pt _ i)
    unfold T
    rw [mk_points]
  rw [he]
  exact WeightedC0.norm_mkCLM_le _ _ _ h

lemma Preserves.norm (hv : Preserves d V) : ‖V‖ ≤ 1 := by
  apply op_bound_basis V zero_le_one
  intro i
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  intro j
  simp only [PosReal.one_val,mul_one]
  refine (hv i j).trans ?_
  unfold ticket
  split
  · exact pow_le_one₀ (rate_pos p).le (rate_lt_one p).le
  exact zero_le_one

lemma Preserves.one (p : ℕ) [Fact p.Prime] (B J : Type) [Fintype B] [Fintype J] :
    Preserves 0 (1 : Op p (Index B J)) := by
  intro i j
  rw [one_apply_eq_self,basis,pt_apply]
  by_cases h : j = i
  · subst j
    simp [ticket]
  rw [ite_eq_right h,norm_zero]
  exact ticket_pos _ _ _ _

lemma Preserves.add (hv : Preserves d V) (hw : Preserves d W) : Preserves d (V+W) := by
  intro i j
  rw [ContinuousLinearMap.add_apply,WeightedC0.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv i j) (hw i j))

lemma Preserves.smul (hv : Preserves d V) {r : ℂ_[p]} (hr : ‖r‖ ≤ 1) :
    Preserves d (r • V) := by
  intro i j
  rw [ContinuousLinearMap.smul_apply,WeightedC0.smul_apply,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (hv i j)

lemma Preserves.sub (hv : Preserves d V) (hw : Preserves d W) : Preserves d (V-W) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ_[p] W]
  exact hv.add (hw.smul (by simp))

lemma Preserves.sum {I : Type} (s : Finset I) (f : I → Op p (Index B J))
    (h : ∀ i ∈ s, Preserves d (f i)) : Preserves d (∑ i ∈ s, f i) := by
  intro x y
  simp only [ContinuousLinearMap.sum_apply,WeightedC0.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (ticket_pos _ _ _ _) fun i hi =>
    h i hi _ _

lemma Preserves.tsum {I : Type} (f : I → Op p (Index B J)) (hs : Summable f)
    (h : ∀ i, Preserves d (f i)) : Preserves d (∑' i, f i) := by
  intro x y
  let L := (WeightedC0.coordCLM y).comp
    (ContinuousLinearMap.apply ℂ_[p] (Space p (Index B J)) (basis p x))
  change ‖L (∑' i, f i)‖ ≤ _
  rw [L.map_tsum hs]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (ticket_pos _ _ _ _) fun i => h i _ _

lemma Preserves.mul (hv : Preserves d V) (hw : Preserves e W) : Preserves (e+d) (V*W) := by
  intro i k
  rw [ContinuousLinearMap.mul_apply]
  apply Rank.Tate.output_bound V _ _ (ticket_pos _ _ _ _)
  intro j
  exact (mul_le_mul (hw i j) (hv j k) (norm_nonneg _) (ticket_pos _ _ _ _)).trans
    (ticket_mul p i j k e d)

lemma Preserves.pow (hv : Preserves 0 V) (n : ℕ) : Preserves 0 (V^n) := by
  induction n with
  | zero => rw [pow_zero];exact Preserves.one p B J
  | succ n ih => rw [pow_succ];simpa using ih.mul hv

lemma Preserves.travel {I : Type} {T : Space p I →L[ℂ_[p]] Space p (Index B J)}
    (hv : Preserves d V) (hf : Rank.Tate.Travel (rate p) mass T) :
    Rank.Tate.Travel (rate p) mass (V.comp T) := by
  intro i y
  apply Rank.Tate.output_bound V _ _ (pow_nonneg (rate_pos p).le _)
  intro x
  refine (mul_le_mul (hf i x) (hv x y) (norm_nonneg _) (pow_nonneg (rate_pos p).le _)).trans ?_
  rw [ticket]
  split
  · rw [← pow_add]
    exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)
  rw [mul_zero]
  exact pow_nonneg (rate_pos p).le _

lemma Preserves.inverse (hv : Preserves 0 V) (hs : ‖1 - V‖ < 1) :
    ∃ U : Op p (Index B J), Preserves 0 U ∧ V*U = 1 ∧ U*V = 1 := by
  let u := Units.oneSub (1 - V) hs
  have he : u.val = V := by simp [u,Units.oneSub]
  refine ⟨u.inv,?_,he ▸ u.val_inv,he ▸ u.inv_val⟩
  exact Preserves.tsum _ (summable_geometric_of_norm_lt_one hs)
    ((Preserves.one p B J).sub hv).pow


/- Simultaneous substitution in commuting variables. -/

def X (p : ℕ) [Fact p.Prime] (j : J) : Op p (Index B J) := along p (raiseX (some j))

lemma X_pt (j : J) (x : Index B J) :
    X p j (basis p x) = basis p (raiseX (some j) x) := along_basis _ _ _

lemma mass_raise (j : J) (x : Index B J) : mass (raiseX (some j) x) = mass x := rfl

lemma deg_raise (j : J) (x : Index B J) : degX (raiseX (some j) x) = degX x + 1 := by
  simp [degX,raiseX,sum_add_distrib]

lemma depth_raise (j : J) (x : Index B J) : depth (raiseX (some j) x) = depth x + 1 := by
  rw [depth,deg_raise,mass_raise,depth]
  omega

lemma preserves_atom (V : Op p (Index B J)) (d : ℤ)
    (f : Index B J → Index B J) (v : Index B J → ℂ_[p])
    (he : ∀ x, V (basis p x) = v x • basis p (f x))
    (hs : ∀ x, v x ≠ 0 → depth (f x) ≤ depth x + d)
    (hv : ∀ x, ‖v x‖ ≤ rate p ^ (mass (f x) - mass x)) :
    Preserves d V := by
  intro x y
  rw [he,WeightedC0.smul_apply,basis,pt_apply]
  by_cases h : y = f x
  · subst y
    rw [ite_eq_left rfl,mul_one]
    by_cases hz : v x = 0
    · rw [hz,norm_zero];exact ticket_pos _ _ _ _
    rw [ticket,ite_eq_left (hs x hz)]
    exact hv _
  rw [ite_eq_right h,mul_zero,norm_zero]
  exact ticket_pos _ _ _ _

lemma X_preserves (p : ℕ) [Fact p.Prime] (j : J) :
    Preserves 1 (X p j : Op p (Index B J)) := by
  exact preserves_atom _ _ (raiseX (some j)) (fun _ => 1) (by simp [X_pt])
    (fun x _ => (depth_raise j x).le) (by simp [mass_raise])

lemma raise_induction (P : Index B J → Prop) (z : ∀ u, P (u,fun _ => 0))
    (s : ∀ x j, P x → P (raiseX (some j) x)) (x : Index B J) : P x := by
  induction hn : degX x generalizing x with
  | zero =>
    have he (j : J) : x.2 j = 0 :=
      Nat.eq_zero_of_le_zero ((single_le_sum (f:=x.2) (fun _ _ => Nat.zero_le _)
        (mem_univ j)).trans hn.le)
    exact (show (x.1,fun _ => 0) = x by rw [← funext he]) ▸ z x.1
  | succ n ih =>
    have hj : ∃ j, 0 < x.2 j := by
      by_contra! hz
      have ht : degX x = 0 := sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hz j)
      omega
    obtain ⟨j,hj⟩ := hj
    let y : Index B J := (x.1,fun i => x.2 i - if i = j then 1 else 0)
    have he : raiseX (some j) y = x := by
      refine Prod.ext rfl ?_
      funext i
      by_cases hi : i = j
      · simp only [raiseX,y,hi,ite_true]; omega
      simp [raiseX,y,hi]
    rw [← he] at hn ⊢
    rw [deg_raise] at hn
    exact s y j (ih y (by omega))

variable (g : J → Op p (Index B J))

def stack (x : Index B J) : List J → Space p (Index B J)
  | [] => basis p (x.1, fun _ => 0)
  | j :: js => (g j ^ x.2 j) (stack x js)

lemma stack_raise (hc : ∀ i j, Commute (g i) (g j)) (x : Index B J) (j : J) (u : List J)
    (hu : u.Nodup) :
    stack g (raiseX (some j) x) u =
      if j ∈ u then g j (stack g x u) else stack g x u := by
  induction u with
  | nil => simp [stack,raiseX]
  | cons i u ih =>
    rw [List.nodup_cons] at hu
    rw [stack,ih hu.2,stack]
    simp only [List.mem_cons]
    by_cases hij : i = j
    · subst i
      simp only [raiseX,ite_eq_right hu.1,ite_true,true_or,pow_succ',ContinuousLinearMap.mul_apply]
    have he : (raiseX (some j) x).2 i = x.2 i := by simp [raiseX,hij]
    simp only [he,or_iff_right (Ne.symm hij)]
    split
    · exact DFunLike.congr_fun ((hc i j).pow_left (x.2 i)).eq _
    rfl

def imagePt (x : Index B J) : Space p (Index B J) := stack g x univ.toList

lemma imagePt_raise (hc : ∀ i j, Commute (g i) (g j)) (x : Index B J) (j : J) :
    imagePt g (raiseX (some j) x) = g j (imagePt g x) := by
  unfold imagePt
  rw [stack_raise g hc x j _ (nodup_toList _),ite_eq_left (by simp)]

lemma imagePt_zero (u : B → ℕ) : imagePt g (u,fun _ => 0) = basis p (u,fun _ => 0) := by
  unfold imagePt
  induction (univ : Finset J).toList with
  | nil => rfl
  | cons i u ih => simp only [stack,pow_zero,one_apply_eq_self,ih]

structure Substitution (g : J → Op p (Index B J)) : Prop where
  preserves : ∀ j, Preserves 1 (g j)
  commute : ∀ i j, Commute (g i) (g j)

variable {g}
namespace Substitution
variable (h : Substitution g)

include h in
lemma norm_point (x : Index B J) : ‖imagePt g x‖ ≤ 1 := by
  refine raise_induction (fun x => ‖imagePt g x‖ ≤ 1) ?_ ?_ x
  · intro u;simp [imagePt_zero,basis,pt_norm]
  intro x j ih
  rw [imagePt_raise _ h.commute]
  exact ((g j).le_opNorm _).trans (mul_le_one₀ (h.preserves j).norm (norm_nonneg _) ih)

def map : Op p (Index B J) := WeightedC0.mkCLM (imagePt g) 1 zero_le_one
  (fun x => by simpa only [PosReal.one_val,mul_one] using h.norm_point x)

lemma map_pt (x : Index B J) : h.map (basis p x) = imagePt g x :=
  mk_points _ _ _ _

lemma map_zero (u : B → ℕ) :
    h.map (basis p (u,fun _ => 0)) = basis p (u,fun _ => 0) := by
  rw [h.map_pt,imagePt_zero]

lemma map_raise (x : Index B J) (j : J) :
    h.map (basis p (raiseX (some j) x)) = g j (h.map (basis p x)) := by
  rw [h.map_pt,h.map_pt,imagePt_raise _ h.commute]

lemma semi (j : J) : h.map * X p j = g j * h.map := by
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,X_pt,h.map_raise]

lemma filtered : Preserves 0 h.map := by
  intro x
  refine raise_induction (fun x => ∀ y, ‖h.map (basis p x) y‖ ≤ ticket p 0 x y) ?_ ?_ x
  · intro u y
    rw [h.map_zero]
    exact Preserves.one p B J _ y
  intro x j ih y
  rw [h.map_raise]
  apply Rank.Tate.output_bound (g j) _ _ (ticket_pos _ _ _ _)
  intro k
  have ht := ticket_mul p x k y 0 1
  rw [zero_add] at ht
  refine (mul_le_mul (ih k) (h.preserves j k y) (norm_nonneg _) (ticket_pos _ _ _ _)).trans
    (ht.trans_eq ?_)
  rw [ticket,ticket,mass_raise,depth_raise,add_zero]

end Substitution

lemma X_comm (p : ℕ) [Fact p.Prime]  (i j : J) :
    Commute (X p i : Op p (Index B J)) (X p j) := by
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,X_pt,X_pt,X_pt,X_pt]
  refine congrArg (basis p) ?_
  exact Prod.ext rfl (funext fun _ => Nat.add_right_comm _ _ _)

lemma X_substitution (p : ℕ) [Fact p.Prime] (B J : Type) [Fintype B] [Fintype J] :
    Substitution (X p : J → Op p (Index B J)) :=
  ⟨X_preserves p,X_comm p⟩

namespace Substitution

variable {u : J → Op p (Index B J)} (h : Substitution g) (k : Substitution u)

lemma near (hs : ∀ j, ‖g j - u j‖ ≤ rate p) : ‖h.map - k.map‖ ≤ rate p := by
  apply op_bound_basis _ (rate_pos p).le
  intro x
  refine raise_induction (fun x => ‖(h.map-k.map) (basis p x)‖ ≤ rate p) ?_ ?_ x
  · intro w
    rw [ContinuousLinearMap.sub_apply,h.map_zero,k.map_zero,sub_self,norm_zero]
    exact (rate_pos p).le
  intro x j ih
  have he : (h.map-k.map) (basis p (raiseX (some j) x)) =
      (g j-u j) (h.map (basis p x)) + u j ((h.map-k.map) (basis p x)) := by
    simp only [ContinuousLinearMap.sub_apply,map_sub,h.map_raise,k.map_raise]
    abel
  rw [he]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le
  · refine ((g j-u j).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans
      (hs j))
    rw [h.map_pt]
    exact h.norm_point _
  exact ((u j).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (k.preserves j).norm).trans ih)

lemma commute_deriv (D : Op p (Index B J))
    (hx : ∀ j, Commute D (X p j)) (hg : ∀ j, Commute D (g j))
    (hz : ∀ w : B → ℕ, h.map (D (basis p (w,fun _ => 0))) = D (basis p (w,fun _ => 0))) :
    Commute h.map D := by
  apply eq_points
  intro x
  refine raise_induction (fun x => (h.map*D) (basis p x) = (D*h.map) (basis p x)) ?_ ?_ x
  · intro w
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hz,h.map_zero]
  intro x j ih
  rw [← X_pt,← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
    mul_assoc,(hx j).eq,← mul_assoc,h.semi,mul_assoc,mul_assoc D,h.semi,← mul_assoc D,
    (hg j).eq,mul_assoc,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply (g j) (D*h.map),ih]

lemma composition_id (he : ∀ j, h.map * u j = X p j * h.map) : h.map * k.map = 1 := by
  apply eq_points
  intro x
  refine raise_induction (fun x => (h.map*k.map) (basis p x) = (1 : Op p _) (basis p x)) ?_ ?_ x
  · intro w
    rw [ContinuousLinearMap.mul_apply,k.map_zero,h.map_zero,one_apply_eq_self]
  intro x j ih
  rw [← X_pt,← ContinuousLinearMap.mul_apply,mul_assoc,k.semi,← mul_assoc,he,
    mul_assoc,ContinuousLinearMap.mul_apply,ih,one_apply_eq_self,one_apply_eq_self]

lemma near_iso (hf : Substitution u) (ht : Substitution g)
    {D : Op p (Index B J)} (hd : Preserves 0 D) (hd₀ : hf.map * D = 1)
    (hd₁ : D * hf.map = 1) (hs : ∀ j, ‖g j - u j‖ ≤ rate p) :
    ∃ V : Op p (Index B J), Preserves 0 V ∧ ht.map*V = 1 ∧ V*ht.map = 1 := by
  have hc : ‖1 - ht.map * D‖ < 1 := by
    rw [← hd₀,← sub_mul]
    have hn := ht.near hf hs
    rw [norm_sub_rev] at hn
    exact (norm_mul_le _ _).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) hd.norm).trans_lt (hn.trans_lt (rate_lt_one _)))
  obtain ⟨U,hu,h₁,h₂⟩ := Preserves.inverse
    (show Preserves 0 (ht.map * D) by simpa using ht.filtered.mul hd) hc
  refine ⟨D*U,by simpa using hd.mul hu,by rw [← mul_assoc,h₁],?_⟩
  have hh := congrArg (· * hf.map) h₂
  rw [mul_assoc U,mul_assoc ht.map,hd₁,mul_one,one_mul] at hh
  rw [mul_assoc,hh,hd₁]

end Substitution


/- Differentiation after removing one mandatory factor from each active Y. -/
def lower (l : B) (x : Index B J) : Index B J :=
  (fun i => x.1 i - if i = l then 1 else 0,x.2)

def der (p : ℕ) [Fact p.Prime] (l : B) : Op p (Index B J) :=
  (along p (lower l)).comp (diagonal p (fun x => x.1 l))

lemma der_basis (l : B) (x : Index B J) :
    der p l (basis p x) = (x.1 l:ℂ_[p]) • basis p (lower l x) := by
  rw [der,ContinuousLinearMap.comp_apply,diagonal_basis,map_smul,along_basis]

lemma mass_lower (l : B) (x : Index B J) (h : 0 < x.1 l) :
    mass (lower l x) + 1 = mass x := by
  have he (i : B) : (lower l x).1 i + (if i = l then 1 else 0) = x.1 i := by
    by_cases hi : i = l <;> simp [lower,hi] <;> omega
  simpa only [mass,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    using sum_congr (s₁:=univ) rfl (fun i _ => he i)

lemma der_preserves (p : ℕ) [Fact p.Prime] (l : B) :
    Preserves 1 (der p l : Op p (Index B J)) := by
  apply preserves_atom _ _ (lower l) (fun x => x.1 l) (der_basis l)
  · intro x hx
    have h := mass_lower l x (Nat.pos_of_ne_zero (by exact_mod_cast hx))
    have he : degX (lower l x) = degX x := rfl
    unfold depth
    rw [he]
    omega
  intro x
  have hm : mass (lower l x) ≤ mass x := sum_le_sum fun i _ => Nat.sub_le _ _
  rw [Nat.sub_eq_zero_of_le hm,pow_zero]
  exact IsUltrametricDist.norm_natCast_le_one _ _

lemma der_X (p : ℕ) [Fact p.Prime] (l : B) (j : J) :
    Commute (der p l) (X p j) := by
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,X_pt,der_basis,der_basis,
    map_smul,X_pt]
  rfl

lemma der_comm (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] (l i : B) :
    Commute (der p l : Op p (Index B J)) (der p i) := by
  by_cases hi : i=l
  · subst i;exact Commute.refl _
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,der_basis,der_basis,
    map_smul,map_smul,der_basis,der_basis,smul_comm]
  have he : lower l (lower i x) = lower i (lower l x) :=
    Prod.ext (funext fun _ => Nat.sub_right_comm _ _ _) rfl
  rw [he]
  simp [lower,hi,Ne.symm hi]

def hop (l : B) (j : Option J) (m : ℕ) (x : Index B J) :=
  raiseX j (slide m l j x)

lemma hop_comm (l i : B) (j k : Option J) (m n : ℕ) (x : Index B J) :
    hop l j m (hop i k n x) = hop i k n (hop l j m x) := by
  ext u <;> simp only [hop,raiseX,slide] <;> omega

lemma mass_hop (l : B) (j : Option J) (m : ℕ) (x : Index B J) :
    mass (hop l j m x) = mass x + m := by simp [hop,raiseX,slide,mass,sum_add_distrib]

lemma depth_hop (l : B) (j : Option J) (m : ℕ) (x : Index B J) :
    depth (hop l j m x) ≤ depth x + 1 := by
  have he : degX (hop l j m x) ≤ degX x + m + 1 := by
    cases j <;> simp [degX,hop,raiseX,slide,sum_add_distrib] <;> omega
  rw [depth,depth,mass_hop]
  omega

lemma hop_lower (i l : B) (hi : i ≠ l) (j : Option J) (m : ℕ) (x : Index B J) :
    lower i (hop l j m x) = hop l j m (lower i x) := by
  refine Prod.ext (funext fun k => ?_) rfl
  by_cases h : k = i
  · simp [lower,hop,raiseX,slide,h,hi]
  simp [lower,hop,raiseX,slide,h]

def pulseMap (c : B → Option J → Bar p) (l : B) (j : Option J) (i : ℕ) : Op p (Index B J) :=
  (jump p (i+1) * teichLift p (c l j) ^ p^(i+1)) • along p (hop l j (p^(i+1)-1))

lemma pulseMap_preserves (c : B → Option J → Bar p) (l : B) (j : Option J) (i : ℕ) :
    Preserves 1 (pulseMap c l j i) := by
  refine preserves_atom _ _ (hop l j (p^(i+1)-1))
    (fun _ => jump p (i+1) * teichLift p (c l j) ^ p^(i+1)) ?_
    (fun x _ => depth_hop l j _ x) ?_
  · intro x;rw [pulseMap,ContinuousLinearMap.smul_apply,along_basis]
  intro x
  rw [mass_hop,Nat.add_sub_cancel_left,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (norm_teichLift_le_one _))).trans (jump_bound _ _)

lemma pulseMap_norm (c : B → Option J → Bar p) (l : B) (j : Option J) (i : ℕ) :
    ‖pulseMap c l j i‖ ≤ rate p ^ (i+1) := by
  rw [pulseMap,norm_smul,norm_mul,norm_pow]
  refine (mul_le_of_le_one_right (by positivity) (along_le _ _)).trans ?_
  refine ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (norm_teichLift_le_one _))).trans (jump_bound _ _)).trans ?_
  have hi := Nat.lt_pow_self (n:=i+1) (Fact.out : p.Prime).one_lt
  exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)

lemma pulseMap_summable (c : B → Option J → Bar p) (l : B) (j : Option J) :
    Summable (pulseMap c l j) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (rate_pos p).le (rate_lt_one p))
  intro i
  exact (pulseMap_norm c l j i).trans (pow_le_pow_of_le_one (rate_pos p).le
    (rate_lt_one p).le (by omega))

def spill (c : B → Option J → Bar p) (l : B) : Op p (Index B J) :=
  ∑ j, ∑' i, pulseMap c l j i

lemma spill_norm (c : B → Option J → Bar p) (l : B) : ‖spill c l‖ ≤ rate p := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rate_pos p).le fun j _ =>
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (rate_pos p).le fun i => ?_
  exact (pulseMap_norm c l j i).trans (pow_le_of_le_one (rate_pos p).le
    (rate_lt_one p).le (by omega))

lemma spill_preserves (c : B → Option J → Bar p) (l : B) : Preserves 1 (spill c l) :=
  Preserves.sum _ _ fun j _ => Preserves.tsum _ (pulseMap_summable _ _ _) (pulseMap_preserves c l j)


lemma spill_X (c : B → Option J → Bar p) (l : B) (j : J) :
    Commute (spill c l) (X p j) := by
  apply Commute.sum_left
  intro u _
  apply Commute.tsum_left
  intro n
  unfold pulseMap
  apply Commute.smul_left
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,X_pt,along_basis,
    along_basis,X_pt]
  refine congrArg (basis p) ?_
  exact Prod.ext rfl (funext fun k => by simp only [raiseX,hop,slide]; omega)

lemma spill_comm (c : B → Option J → Bar p) (l i : B) :
    Commute (spill c l) (spill c i) := by
  apply Commute.sum_left
  intro u _
  apply Commute.sum_right
  intro v _
  apply Commute.tsum_left
  intro n
  apply Commute.tsum_right
  intro m
  unfold pulseMap
  apply Commute.smul_left
  apply Commute.smul_right
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,along_basis,along_basis,
    along_basis,along_basis,hop_comm]

lemma der_spill (c : B → Option J → Bar p) (i l : B) (hi : i ≠ l) :
    Commute (der p i) (spill c l) := by
  apply Commute.sum_right
  intro j _
  apply Commute.tsum_right
  intro n
  unfold pulseMap
  apply Commute.smul_right
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,along_basis,der_basis,
    der_basis,map_smul,along_basis,hop_lower _ _ hi]
  simp [hop,raiseX,slide,hi]

structure Components (Z : B → Op p (Index B J)) : Prop where
  paid : ∀ i, Preserves 1 (Z i)
  commute_x : ∀ i j, Commute (Z i) (X p j)
  pairwise : ∀ i l, Commute (Z i) (Z l)

lemma plain (p : ℕ) [Fact p.Prime] (B J : Type) [Fintype B] [Fintype J] :
    Components (der p : B → Op p (Index B J)) :=
  ⟨der_preserves p,der_X p,der_comm p J⟩

def modDer (c : B → Option J → Bar p) (i : B) : Op p (Index B J) :=
  der p i + spill c i

lemma revised (c : B → Option J → Bar p) : Components (modDer c) := by
  refine ⟨fun i => (der_preserves p i).add (spill_preserves c i),
    fun i j => (der_X p i j).add_left (spill_X c i j),fun i l => ?_⟩
  by_cases hi : i = l
  · subst i; exact Commute.refl _
  exact ((der_comm p J i l).add_right (der_spill c i l hi)).add_left
    (((der_spill c l i (Ne.symm hi)).symm).add_right (spill_comm c i l))

variable {Z : B → Op p (Index B J)}
variable {A : J → B → ℂ_[p]}

def translate (Z : B → Op p (Index B J)) (A : J → B → ℂ_[p]) (j : J) :=
  X p j + ∑ i, A j i • Z i

def Small (A : J → B → ℂ_[p]) := ∀ j i, ‖A j i‖ ≤ 1

lemma Components.transform (h : Components Z) (hA : Small A) :
    Substitution (translate Z A) := by
  refine ⟨fun j => (X_preserves p j).add (Preserves.sum _ _ fun i _ => (h.paid i).smul
    (hA j i)),fun i j => ?_⟩
  unfold translate
  apply Commute.add_left
  · exact (X_comm p i j).add_right (Commute.sum_right _ _ _ fun k _ =>
      (h.commute_x k i).symm.smul_right _)
  apply Commute.sum_left
  intro k _
  exact ((h.commute_x k j).add_right (Commute.sum_right _ _ _ fun l _ =>
    (h.pairwise k l).smul_right _)).smul_left _

lemma ordinary (hA : Small A) : Substitution (translate (der p) A) := (plain p B J).transform hA

lemma ordinary_commute (hA : Small A) (l : B) :
    Commute (ordinary hA).map (der p l) := by
  refine (ordinary hA).commute_deriv _ (der_X _ _) ?_ ?_
  · intro j
    exact (der_X p l j).add_right (Commute.sum_right _ _ _ fun i _ =>
      (der_comm p J l i).smul_right _)
  intro w
  rw [der_basis,map_smul]
  exact congrArg (_ • ·) ((ordinary hA).map_zero _)

lemma Small.neg (hA : Small A) : Small (-A) := fun j i => by
  simpa using hA j i

lemma ordinary_inverse {A' : J → B → ℂ_[p]} (hA : Small A) (hA' : Small A')
    (he : A' = -A) :
    (ordinary hA).map * (ordinary hA').map = 1 := by
  apply Substitution.composition_id
  intro j
  rw [translate,mul_add,(ordinary hA).semi,translate,add_mul,he,mul_sum,sum_mul]
  have hx (i : B) :
      (ordinary hA).map * ((-A) j i • der p i) =
      -((A j i • der p i) * (ordinary hA).map) := by
    rw [Pi.neg_apply,Pi.neg_apply,mul_smul_comm,(ordinary_commute hA i).eq,neg_smul,
      smul_mul_assoc]
  rw [sum_congr rfl (fun i _ => hx i),sum_neg_distrib]
  abel

lemma deform (c : B → Option J → Bar p) (hA : Small A) : Substitution (translate (modDer c) A) := (revised c).transform hA

lemma translated_gap (c : B → Option J → Bar p) (hA : Small A) (j : J) :
    ‖translate (modDer c) A j - translate (der p) A j‖ ≤ rate p := by
  rw [translate,translate,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rate_pos p).le
  intro l _
  rw [← smul_sub,modDer,add_sub_cancel_left,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hA j l)).trans (spill_norm _ _)

theorem deform_inverse (c : B → Option J → Bar p) (hA : Small A) :
    ∃ U : Op p (Index B J), Preserves 0 U ∧
      (deform c hA).map * U = 1 ∧ U * (deform c hA).map = 1 :=
  Substitution.near_iso (ordinary hA) (deform c hA)
    (ordinary hA.neg).filtered (ordinary_inverse hA hA.neg rfl)
    (ordinary_inverse hA.neg hA (neg_neg A).symm) (translated_gap c hA)


/- A right inverse for the linear coefficients makes the substitution an
   intertwiner for all the Y differentials at once. -/
def dualTo (A : J → B → ℂ_[p]) (c : B → Option J → Bar p) :=
  ∀ i l, ∑ j, teichLift p (c i (some j)) * A j l = if i = l then 1 else 0

def linearPart (c : B → Option J → Bar p) (i : B) : Op p (Index B J) :=
  teichLift p (c i none) • 1 + ∑ j : J, teichLift p (c i (some j)) • X p j

lemma Components.intertwine (h : Components Z) (hA : Small A) (c : B → Option J → Bar p)
    (ha : dualTo A c) (i : B) :
    (h.transform hA).map * linearPart c i =
      (linearPart c i + Z i) * (h.transform hA).map := by
  let T := (h.transform hA).map
  have hlin : (∑ j : J, teichLift p (c i (some j)) • translate Z A j) =
      (∑ j : J, teichLift p (c i (some j)) • (X p j : Op p (Index B J))) + Z i := by
    simp only [translate,smul_add,sum_add_distrib,Finset.smul_sum,smul_smul]
    congr 1
    rw [sum_comm]
    unfold dualTo at ha
    simp only [← Finset.sum_smul,ha,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]
  have hprod (j : J) : T * X p j = translate Z A j * T := (h.transform hA).semi _
  change T * _ = _ * T
  rw [linearPart,mul_add,mul_sum,add_assoc,← hlin,add_mul,sum_mul]
  simp only [mul_smul_comm,smul_mul_assoc,hprod,mul_one,one_mul]

structure Switch (c : B → Option J → Bar p) where
  f : Op p (Index B J)
  g : Op p (Index B J)
  fg : f*g = 1
  gf : g*f = 1
  pf : Preserves 0 f
  pg : Preserves 0 g
  small : ‖f-1‖ ≤ rate p
  rule : ∀ i, f * (linearPart c i + der p i) = (linearPart c i + modDer c i) * f

theorem switch_exists (hA : Small A) (c : B → Option J → Bar p) (ha : dualTo A c) :
    Nonempty (Switch c) := by
  let T := (ordinary hA).map
  let U := (ordinary hA.neg).map
  let S := (deform c hA).map
  have htu : T * U = 1 := ordinary_inverse hA hA.neg rfl
  have hut : U * T = 1 := ordinary_inverse hA.neg hA (neg_neg A).symm
  obtain ⟨V,hv,hsv,hvs⟩ := deform_inverse c hA
  change S*V = 1 at hsv
  change V*S = 1 at hvs
  have hu : Preserves 0 U := (ordinary hA.neg).filtered
  refine ⟨S*U,T*V,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_assoc,← mul_assoc U,hut,one_mul,hsv]
  · rw [mul_assoc,← mul_assoc V,hvs,one_mul,htu]
  · simpa using (deform c hA).filtered.mul hu
  · simpa using (ordinary hA).filtered.mul hv
  · rw [← htu,← sub_mul]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu.norm).trans
      ((deform c hA).near (ordinary hA) (translated_gap c hA)))
  intro i
  have e₁ : T * linearPart c i = (linearPart c i + der p i) * T :=
    (plain p B J).intertwine hA c ha i
  have e₂ : S * linearPart c i = (linearPart c i + modDer c i) * S :=
    (revised c).intertwine hA c ha i
  have e₃ := congrArg (fun L => U * L * U) e₁
  simp only [← mul_assoc,hut,one_mul] at e₃
  rw [mul_assoc (U * _),htu,mul_one] at e₃
  rw [mul_assoc,← e₃,← mul_assoc,e₂,mul_assoc]

open Fiber.Row Rank.Chart
variable {F : Frame B (padicValSubring p)} {c : Coeff B (Bar p)}

def rightCoeffs (F : Frame B (padicValSubring p)) (j : Option B) (i : B) : ℂ_[p] :=
  j.elim 0 (fun k => ((↑(F.s k) * F.Q k i : padicValSubring p) : ℂ_[p]))

lemma right_small (F : Frame B (padicValSubring p)) : Small (rightCoeffs F) := by
  intro j i
  cases j with
  | none => simp [rightCoeffs]
  | some k =>
    unfold rightCoeffs
    simp only [Option.elim_some]
    generalize (↑(F.s k) * F.Q k i : padicValSubring p) = a
    exact a.property

lemma right_dual (h : matchesFrame F (Float.liftCoeff c)) : dualTo (rightCoeffs F) c := by
  intro i l
  rw [Fintype.sum_option]
  have he (k : B) : teichLift p (c i (some (some k))) * rightCoeffs F (some k) l =
      ((F.P i k * F.Q k l : padicValSubring p) : ℂ_[p]) := by
    change ((Float.liftCoeff c i (some (some k)) * (↑(F.s k) * F.Q k l) :
      padicValSubring p) : ℂ_[p]) = _
    rw [← h.1,← mul_assoc,mul_assoc (F.P i k),Units.inv_mul,mul_one]
  simp only [rightCoeffs,Option.elim_none,mul_zero,zero_add] at *
  rw [sum_congr rfl (fun k _ => he k)]
  have hh := congrArg (padicValSubring p).subtype (F.pq i l)
  simp only [map_sum,apply_ite (padicValSubring p).subtype,map_one,map_zero] at hh
  exact hh

def buildSwitch (h : matchesFrame F (Float.liftCoeff c)) : Switch c :=
  (switch_exists (right_small F) c (right_dual h)).some

end GpFruit.Raw.Canonical
end
