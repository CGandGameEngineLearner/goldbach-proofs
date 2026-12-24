import Conjectures.Goldbach.DswStepGammaProgression.Attach

/- Horizontal maps on the quotient row. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric Equiv
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical
open Cut

variable {p t : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {M : Finset B} {i l : B} {j k : J}
variable {c : B → Option J → Bar p}

lemma commute_flux {U : Op p (Index B J)} {v : Option J}
    (hu : Commute U (along p (shift i v))) :
    Commute U (flux c i v) := by
  apply Commute.tsum_right
  intro n
  exact (hu.pow_right _).smul_right _

lemma flux_comm (c : B → Option J → Bar p) (i l : B) (v w : Option J) :
    Commute (flux c i v) (flux c l w) := by
  apply commute_flux
  apply Commute.symm
  apply commute_flux
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,along_basis]
  apply congrArg (basis p)
  exact Prod.ext (funext fun _ => Nat.add_right_comm _ _ _) (funext fun _ => Nat.add_right_comm _ _ _)

def xdeg (p : ℕ) [Fact p.Prime] (B : Type) (j : J) : Op p (Index B J) :=
  diagonal p (fun x => x.2 j)

def ydeg (p : ℕ) [Fact p.Prime] (J : Type) (i : B) : Op p (Index B J) :=
  diagonal p (fun x => x.1 i)

lemma diag_diag (p : ℕ) [Fact p.Prime] {I : Type} (f g : I → ℕ) :
    Commute (diagonal p f) (diagonal p g) := by
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,diagonal_basis,map_smul]
  rw [smul_comm]

lemma xdeg_flux {v : Option J} (h : some j ≠ v) :
    Commute (xdeg p B j) (flux c i v) := by
  apply commute_flux
  apply eq_points
  intro x
  have he : (shift i v x).2 j = x.2 j := by simp [shift,h]
  simp only [xdeg,ContinuousLinearMap.mul_apply,diagonal_basis,map_smul,along_basis,he]

lemma ydeg_flux {v : Option J} (h : i ≠ l) :
    Commute (ydeg p J i) (flux c l v) := by
  apply commute_flux
  apply eq_points
  intro x
  have he : (shift l v x).1 i = x.1 i := by simp [shift,h]
  simp only [ydeg,ContinuousLinearMap.mul_apply,diagonal_basis,map_smul,along_basis,he]

lemma diff_flux (c : B → Option J → Bar p) (i : B) (j : J) :
    Commute (xdeg p B j - ydeg p J i) (flux c i (some j)) := by
  apply commute_flux
  apply eq_points
  intro x
  have hx : (shift i (some j) x).2 j = x.2 j + 1 := by simp [shift]
  have hy : (shift i (some j) x).1 i = x.1 i + 1 := by simp [shift]
  simp only [xdeg,ydeg,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
    diagonal_basis,map_sub,map_smul,along_basis,hx,hy,Nat.cast_add,add_smul]
  abel

lemma dx_comm (c : B → Option J → Bar p) (j k : J) : Commute (Dx c j) (Dx c k) := by
  by_cases h : j = k
  · rw [h]
  unfold Dx
  apply Commute.add_left <;> apply Commute.add_right
  · exact diag_diag _ _ _
  · exact Commute.sum_right _ _ _ fun _ _ => xdeg_flux (by simpa)
  · exact (Commute.sum_right _ _ _ fun _ _ => xdeg_flux (by simpa using Ne.symm h)).symm
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  exact fun l _ => flux_comm _ _ _ _ _

lemma dx_dy (c : B → Option J → Bar p) (j : J) (i : B) : Commute (Dx c j) (Dy c i) := by
  let X := xdeg p B j
  let Y := ydeg p J i
  let U := ∑ l, flux c l (some j)
  let V := ∑ v, flux c i v
  let W := flux c i (some j)
  have huv : U * V = V * U := by
    apply Commute.sum_left
    intro l _
    apply Commute.sum_right
    exact fun _ _ => flux_comm _ _ _ _ _
  have hx : X * V - V * X = X * W - W * X := by
    unfold V
    rw [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
    exact sum_eq_single _ (fun v _ h => sub_eq_zero.mpr (xdeg_flux (Ne.symm h)).eq)
      (fun h => (h (mem_univ _)).elim)
  have hy : Y * U - U * Y = Y * W - W * Y := by
    unfold U
    rw [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
    exact sum_eq_single _ (fun v _ h => sub_eq_zero.mpr (ydeg_flux (Ne.symm h)).eq)
      (fun h => (h (mem_univ _)).elim)
  have hd : (X-Y) * W = W * (X-Y) := (diff_flux c i j).eq
  have hxy : X * Y = Y * X := (diag_diag _ _ _).eq
  change (X+U)*(Y+V) = (Y+V)*(X+U)
  rw [sub_mul,mul_sub] at hd
  simp only [add_mul,mul_add,hxy,huv]
  linear_combination (norm := abel) hx - hy + hd


lemma flux_live (c : B → Option J → Bar p) (i : B) (v : Option J) {z : Index B J}
    (hz : valid t M z) : Live (valid t M) (flux c i v (basis p z)) := by
  intro y hy
  let L := (WeightedC0.coordCLM y).comp
    (ContinuousLinearMap.apply ℂ_[p] (Space p (Index B J)) (basis p z))
  change L (∑' r, jumpMap c i v r) = 0
  rw [L.map_tsum (jump_summable c i v)]
  refine (tsum_congr (g:=fun _ : ℕ => (0:ℂ_[p])) ?_).trans tsum_zero
  intro r
  change jumpMap c i v r (basis p z) y = 0
  rw [jumpMap,ContinuousLinearMap.smul_apply,along_slide,WeightedC0.smul_apply,
    show basis p (slide (p^r) i v z) y = 0 from live_basis p (valid_slide hz i v _) y hy,mul_zero]

lemma dx_live (c : B → Option J → Bar p) (j : J) {x : Space p (Index B J)}
    (hx : Live (valid t M) x) : Live (valid t M) (Dx c j x) := by
  refine maps_live ?_ x hx
  intro z hz y hy
  rw [show Rank.Tate.basis p z = basis p z from rfl,Dx,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,diagonal_basis,WeightedC0.add_apply,WeightedC0.smul_apply,
    show basis p z y = 0 from live_basis p hz y hy,mul_zero,zero_add,WeightedC0.sum_apply]
  exact sum_eq_zero fun i _ => flux_live c i (some j) hz y hy

lemma raise_flux (c : B → Option J → Bar p) (v w : Option J) (i : B) :
    Commute (along p (raiseX v)) (flux c i w) := by
  apply commute_flux
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,along_basis,shift_raise]

lemma raise_dy (c : B → Option J → Bar p) (v : Option J) (i : B) :
    Commute (along p (raiseX v)) (Dy c i) := by
  apply Commute.add_right
  · apply eq_points
    intro x
    simp only [ContinuousLinearMap.mul_apply,diagonal_basis,along_basis,map_smul]
    rfl
  apply Commute.sum_right
  exact fun w _ => raise_flux _ _ _ _

theorem move_var (c : B → Option J → Bar p) (v : Option J) (k : J)
    (x : Space p (Index B J)) :
    along p (raiseX v) (Dx c k x) =
      Dx c k (along p (raiseX v) x) + shiftBy p v k • along p (raiseX v) x := by
  let U : Op p (Index B J) := along p (raiseX v)
  have he : U * xdeg p B k = xdeg p B k * U + shiftBy p v k • U := by
    apply eq_points
    intro z
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,xdeg,diagonal_basis,map_smul,U,along_basis]
    rw [show (raiseX v z).2 k = z.2 k + if some k = v then 1 else 0 from rfl,
      Nat.cast_add,shiftBy,add_smul,neg_smul]
    abel
  have hu : Commute U (∑ i, flux c i (some k)) := by
    apply Commute.sum_right
    exact fun _ _ => raise_flux _ _ _ _
  have hh : U * Dx c k = Dx c k * U + shiftBy p v k • U := by
    change U * (xdeg p B k + _) = (xdeg p B k + _) * U + _
    rw [mul_add,add_mul,he,hu.eq,add_right_comm]
  exact DFunLike.congr_fun hh x

lemma dx_expand (c : B → Option J → Bar p) (j : J) :
    Dx c j = Raw.Dx c j + ∑ i, tailFlux c i (some j) := by
  simp only [Dx,Raw.Dx,flux_expand,sum_add_distrib,add_assoc]

lemma dx_near (c : B → Option J → Bar p) (j : J) : ‖Dx c j - Raw.Dx c j‖ ≤ rate p := by
  rw [dx_expand,add_sub_cancel_left]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rate_pos p).le
  intro i _
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (rate_pos p).le fun r =>
    (norm_jumpMap _ _ _ _).trans ?_
  exact pow_le_of_le_one (rate_pos p).le (rate_lt_one p).le
    (by have := Nat.lt_pow_self (n:=r+1) (Fact.out : p.Prime).one_lt; omega)


namespace Switch
open Fiber.Row
open Rank.Line (usable indexWeight)
open Float (rawSpace quotient Chart)
variable [DecidableEq B]
variable {c c' c'' : Coeff B (Bar p)}
variable {F F' F'' : Rank.Chart.Frame B (padicValSubring p)}
variable {π : Perm (Option B)} {a : Option B → ℕ} {Q : ℕ}
variable {U : Family p B (Option B)}
variable (S : Switch c) (D : Switch c') (C : Chart F c) (E : Chart F' c')

def column (t : ℕ) (k : Option B) : Op p (Rank.Line.Index B) :=
  (S.project C t).comp ((Dx c k).comp (S.lift C t))

def line (t : ℕ) (j : Option (Option B)) : Op p (Rank.Line.Index B) :=
  (S.project C t).comp ((along p (raiseX j)).comp (S.lift C (t+1)))

lemma column_live (t : ℕ) (k : Option B) (x : quotient p B) :
    Live (usable t) (S.column C t k x) := S.projected C t _

lemma line_live (t : ℕ) (j : Option (Option B)) (x : quotient p B) :
    Live (usable t) (S.line C t j x) := S.projected C t _

lemma column_val (t : ℕ) (k : Option B) (x : quotient p B) :
    S.column C t k x = S.project C t (Dx c k (S.lift C t x)) := rfl

lemma line_val (t : ℕ) (j : Option (Option B)) (x : quotient p B) :
    S.line C t j x = S.project C t (along p (raiseX j) (S.lift C (t+1) x)) := rfl

lemma column_apply {x : rawSpace p B} (hx : Live (valid t ∅) x) (k : Option B) :
    S.column C t k (S.project C t x) = S.project C t (Dx c k x) := by
  refine S.pass C ((S.project C t).comp (Dx c k)) ?_ hx
  intro i v hv
  have he : Dx c k (Dy c i v) = Dy c i (Dx c k v) := DFunLike.congr_fun (dx_dy c k i).eq v
  rw [ContinuousLinearMap.comp_apply,he]
  exact S.kill C (dx_live c k hv)

lemma line_apply {x : rawSpace p B} (hx : Live (valid (t+1) ∅) x) (j : Option (Option B)) :
    S.line C t j (S.project C (t+1) x) = S.project C t (along p (raiseX j) x) := by
  refine S.pass C ((S.project C t).comp (along p (raiseX j))) ?_ hx
  intro i v hv
  have he : along p (raiseX j) (Dy c i v) = Dy c i (along p (raiseX j) v) :=
    DFunLike.congr_fun (raise_dy c j i).eq v
  rw [ContinuousLinearMap.comp_apply,he]
  exact S.kill C (Float.times_live _ _ hv)

lemma column_comm (t : ℕ) (j k : Option B) : Commute (S.column C t j) (S.column C t k) := by
  apply ContinuousLinearMap.ext
  intro x
  have hx := S.lifted C t x
  have he : Dx c j (Dx c k (S.lift C t x)) = Dx c k (Dx c j (S.lift C t x)) :=
    DFunLike.congr_fun (dx_comm c j k).eq _
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,column_val S C t j x,
    column_val S C t k x,S.column_apply C (dx_live c k hx),S.column_apply C (dx_live c j hx),he]

lemma line_comm (t : ℕ) (j k : Option (Option B)) (x : quotient p B) :
    S.line C t j (S.line C (t+1) k x) = S.line C t k (S.line C (t+1) j x) := by
  have hx := S.lifted C (t+2) x
  rw [line_val S C (t+1) k x,line_val S C (t+1) j x,
    S.line_apply C (Float.times_live k _ hx),S.line_apply C (Float.times_live j _ hx),
    Raw.commute_along j k]

lemma line_var (t : ℕ) (j : Option (Option B)) (k : Option B) (x : quotient p B) :
    S.line C t j (S.column C (t+1) k x) =
      S.column C t k (S.line C t j x) + shiftBy p j k • S.line C t j x := by
  have hx := S.lifted C (t+1) x
  rw [column_val S C (t+1) k x,line_val S C t j x,
    S.line_apply C (dx_live c k hx),S.column_apply C (Float.times_live j _ hx),
    Canonical.move_var,map_add,map_smul]

lemma reduce_column (h : Branch c c' t π Q a U) (k : Option B) (x : quotient p B) :
    S.reduce D C E t U (S.column C t k x) =
      (Q:ℂ_[p]) • D.column E t (π k) (S.reduce D C E t U x) +
        (a k:ℂ_[p]) • S.reduce D C E t U x := by
  have hx := S.lifted C t x
  rw [column_val,S.reduce_project D C E h _ (dx_live c k hx),h.x _ _ _ hx,map_add,map_smul,
    map_smul,reduce_val,D.column_apply E (h.stable _ _ hx)]

def turn (π : Perm (Option B)) (t : ℕ) (a : Option B → ℕ) :=
  S.reduce D C E t (link π c t a)

lemma turn_travel (h : Twist π (powerUp c) c') (t : ℕ) (a : Option B → ℕ) :
    Rank.Tate.Travel (rate p) indexWeight (S.turn D C E π t a) :=
  S.reduce_travel D C E (link_active h t a) (link_travel π c t a ∅)

lemma turn_raw (h : Twist π (powerUp c) c') (ha : ∀ j, a j < p)
    (ht : permits p t a) (j : Option (Option B)) (x : quotient p B) :
    S.turn D C E π t a (S.line C t j x) =
      D.project E t (close p π (operator c t ∅ a
        (along p (raiseX j) (S.lift C (t+1) x)))) := by
  rw [line_val,turn,S.reduce_project D C E (link_branch h ha ht) _
    (Float.times_live j _ (S.lifted C (t+1) x))]
  rfl

lemma turn_no_carry (h : Twist π (powerUp c) c') (ha : ∀ j, a j < p)
    (ht : permits p t a) (j : Option B) (hj : a j + 1 < p) (x : quotient p B) :
    S.turn D C E π t (up a j) (S.line C t (some j) x) =
      S.turn D C E π t a (S.line C t none x) := by
  have ha' (i) : up a j i < p := by
    by_cases he : i=j
    · simpa [up,he] using hj
    simpa [up,he] using ha i
  rw [turn_raw S D C E h ha' (ht.up j),turn_raw S D C E h ha ht,raise_zero]
  rw [Canonical.chain_up ht c j _ (S.lifted C (t+1) x)]


lemma turn_carry_zero (h : Twist π (powerUp c) c') (ha : ∀ j, a j < p)
    (ht : permits p (t+1) a) (x : quotient p B) :
    S.turn D C E π t a (S.line C t none x) =
      D.line E t none (S.turn D C E π (t+1) a x) := by
  have hh := (link_active h (t+1) a).range ∅ (S.lift C (t+1) x)
  rw [turn_raw S D C E h ha ht.lower,raise_zero,Canonical.chain_zero ht c _ (S.lifted C (t+1) x)]
  rw [turn,reduce_val,D.line_apply E hh,raise_zero]
  rfl

lemma turn_carry (h : Twist π (powerUp c) c') (ha : ∀ j, a j < p)
    (ht : permits p (t+1) a) (j : Option B) (hj : a j = p-1) (x : quotient p B) :
    S.turn D C E π t (reset a j) (S.line C t (some j) x) =
      D.line E t (some (π j)) (S.turn D C E π (t+1) a x) := by
  have ha' (i) : reset a j i < p := by
    unfold reset
    split
    · exact (Fact.out : p.Prime).pos
    exact ha _
  have hh := (link_active h (t+1) a).range ∅ (S.lift C (t+1) x)
  rw [turn_raw S D C E h ha' (ht.reset hj),Canonical.chain_hit ht c hj _ (S.lifted C (t+1) x),
    close_raise,turn,reduce_val,D.line_apply E hh]
  rfl

end Switch
end GpFruit.Raw.Canonical


namespace GpFruit.Raw.Canonical

open Cut
variable {p t n m d e : ℕ} [Fact p.Prime] {I K L : Type}
variable {g : I → ℕ} {h : K → ℕ} {w : L → ℕ}

abbrev Hom (p : ℕ) [Fact p.Prime] (I K : Type) := Space p I →L[ℂ_[p]] Space p K

def Tilt (g : I → ℕ) (h : K → ℕ) (d : ℕ) (A : Hom p I K) : Prop :=
  ∀ i k, ‖A (basis p i) k‖ ≤ rate p ^ (h k - (g i + d))

def Near (A B : Hom p I K) : Prop := ‖A-B‖ ≤ rate p

variable {A A' V : Hom p I K} {D D' : Hom p K L}

lemma tilt_comp_bound (a b c d e : ℕ) (p : ℕ) [Fact p.Prime] :
    rate p ^ (b - (a+d)) * rate p ^ (c - (b+e)) ≤ rate p ^ (c - (a+(d+e))) := by
  rw [← pow_add]
  exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)

lemma Tilt.norm (ha : Tilt g h d A) : ‖A‖ ≤ 1 := by
  apply op_bound_basis A zero_le_one
  intro i
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  intro k
  simp only [PosReal.one_val,mul_one]
  exact (ha i k).trans (pow_le_one₀ (rate_pos p).le (rate_lt_one p).le)

lemma Tilt.comp (hd : Tilt h w e D) (ha : Tilt g h d A) :
    Tilt g w (d+e) (D.comp A) := by
  intro i l
  apply Rank.Tate.output_bound D _ _ (pow_nonneg (rate_pos p).le _)
  intro k
  exact (mul_le_mul (ha i k) (hd k l) (norm_nonneg _) (pow_nonneg (rate_pos p).le _)).trans
    (tilt_comp_bound _ _ _ _ _ _)

lemma Tilt.after (hd : Tilt h w 0 D) (ha : Tilt g h d A) :
    Tilt g w d (D.comp A) := hd.comp ha

lemma Tilt.before (hd : Tilt h w e D) (ha : Tilt g h 0 A) :
    Tilt g w e (D.comp A) := by simpa using hd.comp ha

lemma Tilt.travel (hd : Tilt h w 0 D) (ha : Rank.Tate.Travel (rate p) h A) :
    Rank.Tate.Travel (rate p) w (D.comp A) := by
  intro i l
  apply Rank.Tate.output_bound D _ _ (pow_nonneg (rate_pos p).le _)
  intro k
  refine (mul_le_mul (ha i k) (hd k l) (norm_nonneg _) (pow_nonneg (rate_pos p).le _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)

lemma Tilt.step (ha : Tilt g h d A) (he : d ≤ e) : Tilt g h e A := by
  intro i k
  exact (ha i k).trans (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega))

lemma Tilt.one (p : ℕ) [Fact p.Prime] (g : I → ℕ) : Tilt g g 0 (1:Op p I) := by
  intro i k
  rw [one_apply_eq_self,show basis p i k = _ from Rank.Tate.basis_apply _ _]
  split
  · subst k; simp
  rw [norm_zero]
  exact pow_nonneg (rate_pos p).le _

lemma Tilt.add (ha : Tilt g h d A) (hv : Tilt g h d V) : Tilt g h d (A+V) := by
  intro i k
  rw [ContinuousLinearMap.add_apply,WeightedC0.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i k) (hv i k))

lemma Tilt.sub (ha : Tilt g h d A) (hv : Tilt g h d V) : Tilt g h d (A-V) := by
  intro i k
  rw [ContinuousLinearMap.sub_apply,WeightedC0.sub_apply]
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i k) (by rw [norm_neg]; exact hv i k))

lemma Tilt.sum {ι : Type} (s : Finset ι) (f : ι → Hom p I K)
    (hf : ∀ i ∈ s, Tilt g h d (f i)) : Tilt g h d (∑ i ∈ s, f i) := by
  intro i k
  rw [ContinuousLinearMap.sum_apply,WeightedC0.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (rate_pos p).le _)
    fun j hj => hf j hj _ _

lemma Tilt.tsum {ι : Type} (f : ι → Hom p I K) (hs : Summable f)
    (hf : ∀ i, Tilt g h d (f i)) : Tilt g h d (∑' i, f i) := by
  intro i k
  let T := (WeightedC0.coordCLM k).comp
    (ContinuousLinearMap.apply ℂ_[p] (Space p K) (basis p i))
  change ‖T (∑' j, f j)‖ ≤ _
  rw [T.map_tsum hs]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (pow_nonneg (rate_pos p).le _)
    fun j => hf j _ _

lemma Tilt.mul {A V : Op p I} (ha : Tilt g g d A) (hv : Tilt g g e V) :
    Tilt g g (e+d) (A*V) := ha.comp hv

lemma Tilt.pow {A : Op p I} (ha : Tilt g g d A) (n : ℕ) :
    Tilt g g (n*d) (A^n) := by
  induction n with
  | zero => rw [pow_zero,zero_mul]; exact Tilt.one _ _
  | succ n ih => rw [pow_succ',Nat.succ_mul]; exact ha.mul ih

lemma Tilt.inverse {A : Op p I} (ha : Tilt g g 0 A) (hn : Near A 1) :
    ∃ U : Op p I, Tilt g g 0 U ∧ A*U = 1 ∧ U*A = 1 := by
  have hs : ‖1-A‖ < 1 := by rw [norm_sub_rev]; exact lt_of_le_of_lt (show ‖A-1‖ ≤ rate p from hn) (rate_lt_one p)
  let u := Units.oneSub (1 - A) hs
  have he : u.val = A := by simp [u,Units.oneSub]
  refine ⟨u.inv,?_,he ▸ u.val_inv,he ▸ u.inv_val⟩
  have hh (i : ℕ) : Tilt g g 0 ((1-A)^i) := by
    simpa only [Nat.mul_zero] using ((Tilt.one p g).sub ha).pow i
  exact Tilt.tsum _ (summable_geometric_of_norm_lt_one hs) hh

lemma Tilt.lower {T : Rank.Tate.Lattice p I →ₗ[padicValSubring p] Rank.Tate.Lattice p K}
    (hl : Rank.Tate.Lower g h T) : Tilt g h 0 (Rank.Tate.extend T) := by
  intro i k
  change ‖Rank.Tate.extend T (Rank.Tate.basis p i) k‖ ≤ _
  rw [Rank.Tate.extend_matrix]
  by_cases hh : g i < h k
  · rw [hl i k hh]
    change ‖(0 : ℂ_[p])‖ ≤ _
    rw [norm_zero]
    exact pow_nonneg (rate_pos p).le _
  rw [Nat.add_zero,Nat.sub_eq_zero_of_le (not_lt.mp hh),pow_zero]
  exact (T (Finsupp.single i 1) k).property

lemma Near.refl (A : Hom p I K) : Near A A := by
  rw [Near,sub_self,norm_zero]; exact (rate_pos p).le

lemma Near.symm (ha : Near A V) : Near V A := by rw [Near,norm_sub_rev]; exact ha

lemma Near.trans (ha : Near A A') (hb : Near A' V) : Near A V := by
  rw [Near,← sub_add_sub_cancel A A' V]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

lemma Near.comp (hd : Near D D') (ha : Near A A') (hd' : ‖D'‖ ≤ 1) (ha' : ‖A‖ ≤ 1) :
    Near (D.comp A) (D'.comp A') := by
  refine Near.trans (A':=D'.comp A) ?_ ?_
  · rw [Near,← ContinuousLinearMap.sub_comp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ha').trans hd)
  rw [Near,← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hd').trans ha)

lemma Near.apply (ha : Near A V) {x : Space p I} (hx : ‖x‖ ≤ 1) : ‖A x - V x‖ ≤ rate p :=
  ((A-V).le_opNorm x).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ha)


variable {B J : Type} [Fintype B] [Fintype J] {M : Finset B}
variable {U : Op p (Index B J)}

lemma Preserves.tilt (hu : Preserves 0 U) (M : Finset B) :
    Tilt (height M) (height M) 0 U := by
  intro i k
  refine (hu _ _).trans ?_
  rw [ticket]
  split
  · exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by unfold height; omega)
  exact pow_nonneg (rate_pos p).le _

lemma tilt_monomial (f : I → K) (a : I → ℂ_[p])
    (hf : ∀ i, A (basis p i) = a i • basis p (f i))
    (hb : ∀ i, ‖a i‖ ≤ rate p ^ (h (f i) - (g i + d))) : Tilt g h d A := by
  intro i k
  rw [hf,WeightedC0.smul_apply,show basis p (f i) k = _ from Rank.Tate.basis_apply _ _]
  split
  · subst k; rw [mul_one];exact hb i
  rw [mul_zero,norm_zero]
  exact pow_nonneg (rate_pos p).le _

lemma tilt_along (p : ℕ) [Fact p.Prime] (f : I → K) (hf : ∀ i, h (f i) ≤ g i + d) :
    Tilt g h d (along p f) := by
  refine tilt_monomial f (fun _ => 1) (by simp [along_basis]) ?_
  intro i
  rw [Nat.sub_eq_zero_of_le (hf i),pow_zero,norm_one]

lemma tilt_raise (p : ℕ) [Fact p.Prime] (M : Finset B) (j : Option J) :
    Tilt (height M) (height M) 0 (along p (raiseX j)) :=
  tilt_along _ _ (fun _ => le_rfl)

lemma tilt_diagonal (p : ℕ) [Fact p.Prime] (g : I → ℕ) (f : I → ℕ) :
    Tilt g g 0 (diagonal p f) := by
  refine tilt_monomial id (fun x => f x) (diagonal_basis p f) ?_
  intro i
  simp only [id_eq,Nat.add_zero,Nat.sub_self,pow_zero]
  exact IsUltrametricDist.norm_natCast_le_one _ _

lemma tilt_jump (c : B → Option J → Bar p) (M : Finset B) (i : B) (v : Option J) (n : ℕ) :
    Tilt (height M) (height M) 1 (jumpMap c i v n) := by
  refine tilt_monomial (slide (p^n) i v) (fun _ => jump p n * teichLift p (c i v) ^ p^n) ?_ ?_
  · intro x
    rw [jumpMap,ContinuousLinearMap.smul_apply,along_slide]
  intro x
  have ht : mass (slide (p^n) i v x) = mass x + p^n := mass_hop i v (p^n) x
  rw [norm_mul,norm_pow]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (norm_teichLift_le_one _))).trans ((jump_bound p n).trans ?_)
  exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by unfold height; omega)

lemma tilt_flux (c : B → Option J → Bar p) (M : Finset B) (i : B) (v : Option J) :
    Tilt (height M) (height M) 1 (flux c i v) :=
  Tilt.tsum _ (jump_summable c i v) (tilt_jump c M i v)

lemma tilt_dx (c : B → Option J → Bar p) (M : Finset B) (j : J) :
    Tilt (height M) (height M) 1 (Dx c j) :=
  ((tilt_diagonal p (height M) (fun x => x.2 j)).step zero_le_one).add
    (Tilt.sum _ _ fun i _ => tilt_flux c M i (some j))

lemma Near.norm (ha : Near A V) (hv : ‖V‖ ≤ 1) : ‖A‖ ≤ 1 := by
  have he : ‖A - V + V‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((show ‖A-V‖ ≤ rate p from ha).trans (rate_lt_one p).le) hv)
  rwa [sub_add_cancel] at he

namespace Switch
open Fiber.Row
open Rank.Line (usable indexWeight)
open Float (rawSpace quotient Chart)
variable [DecidableEq B]
variable {c : Coeff B (Bar p)} {F : Rank.Chart.Frame B (padicValSubring p)}
variable (S : Switch c) (C : Chart F c)

lemma proj_tilt (t : ℕ) : Tilt (height ∅) indexWeight 0 (Float.proj C t) := by
  have ha := Tilt.lower (Cut.lower (Float.project_unit C t))
  rw [Rank.Tate.extend_comp] at ha
  exact ha

lemma incl_tilt (t : ℕ) : Tilt indexWeight (height ∅) 0 (Float.incl C t) := by
  have ha := Tilt.lower (Cut.lower (Float.lift_unit C t))
  rw [Rank.Tate.extend_comp] at ha
  exact ha

lemma project_tilt (t : ℕ) : Tilt (height ∅) indexWeight 0 (S.project C t) :=
  (proj_tilt C t).after ((adjust_preserves S.pg t ∅).tilt ∅)

lemma lift_tilt (t : ℕ) : Tilt indexWeight (height ∅) 0 (S.lift C t) :=
  ((adjust_preserves S.pf t ∅).tilt ∅).after (incl_tilt C t)

lemma column_tilt (t : ℕ) (k : Option B) : Tilt indexWeight indexWeight 1 (S.column C t k) :=
  (S.project_tilt C t).after ((tilt_dx c ∅ k).before (S.lift_tilt C t))

lemma line_tilt (t : ℕ) (j : Option (Option B)) : Tilt indexWeight indexWeight 0 (S.line C t j) :=
  (S.project_tilt C t).after ((tilt_raise p ∅ j).after (S.lift_tilt C (t+1)))

lemma project_near (t : ℕ) : Near (S.project C t) (Float.proj C t) := by
  have hg : Near (adjust t ∅ S.g) 1 := (adjust_bound S.g t ∅).trans S.small_g
  have hn := (Near.refl (Float.proj C t)).comp hg (proj_tilt C t).norm (adjust_preserves S.pg t ∅).norm
  have he : (Float.proj C t).comp (1:Op p (Key B)) = Float.proj C t := by ext1; rfl
  rwa [he] at hn

lemma lift_near (t : ℕ) : Near (S.lift C t) (Float.incl C t) := by
  have hf : Near (adjust t ∅ S.f) 1 := (adjust_bound S.f t ∅).trans S.small
  have hn := hf.comp (Near.refl (Float.incl C t)) ContinuousLinearMap.norm_id_le (incl_tilt C t).norm
  have he : (1:Op p (Key B)).comp (Float.incl C t) = Float.incl C t := by ext1; rfl
  rwa [he] at hn

lemma column_near (t : ℕ) (k : Option B) :
    Near (S.column C t k) ((Float.proj C t).comp ((Raw.Dx c k).comp (Float.incl C t))) := by
  have hx : Near (Dx c k) (Raw.Dx c k) := dx_near c k
  exact (S.project_near C t).comp
    (hx.comp (S.lift_near C t) (hx.symm.norm (tilt_dx c ∅ k).norm) (S.norm_lift C t))
    (proj_tilt C t).norm ((tilt_dx c ∅ k).before (S.lift_tilt C t)).norm

lemma line_near (t : ℕ) (j : Option (Option B)) :
    Near (S.line C t j) ((Float.proj C t).comp ((along p (raiseX j)).comp (Float.incl C (t+1)))) :=
  (S.project_near C t).comp
    ((Near.refl _).comp (S.lift_near C (t+1)) (along_le p _) (S.norm_lift C _))
    (proj_tilt C t).norm ((tilt_raise p ∅ j).after (S.lift_tilt C _)).norm


lemma column_apply_near (k : Option B) {x : quotient p B} (hx : Live (usable t) x)
    (hn : ‖x‖ ≤ 1) :
    ‖S.column C t k x - Rank.Tate.extend (Rank.Line.column F.a 1 k) x‖ ≤ rate p := by
  have he := (S.column_near C t k).apply hn
  rwa [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Float.project_dx C (Float.included C t x),Float.project_included C x hx] at he

lemma line_apply_near (j : Option (Option B)) {x : quotient p B} (hx : Live (usable (t+1)) x)
    (hn : ‖x‖ ≤ 1) :
    ‖S.line C t j x - Rank.Tate.extend (lineMult F j) x‖ ≤ rate p := by
  have he := (S.line_near C t j).apply hn
  rwa [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Float.project_times C (Float.included C (t+1) x),Float.project_included C x hx] at he

end Switch
end GpFruit.Raw.Canonical

