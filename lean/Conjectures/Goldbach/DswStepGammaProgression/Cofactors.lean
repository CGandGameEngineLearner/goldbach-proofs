import Conjectures.Goldbach.DswStepGammaProgression.Calibration

/- The relation at level zero, obtained by alternating the row factors. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric Equiv
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical
open Cut

variable {p t n : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {M : Finset B} {i l : B} {j k : J}
variable {c : B → Option J → Bar p}

def strand (c : B → Option J → Bar p) (i : B) (j : J) (n : ℕ) : Op p (Index B J) :=
  (jump p n * teichLift p (c i (some j)) ^ p^n) • along p (hop i (some j) (p^n-1))

lemma strand_jump (c : B → Option J → Bar p) (i : B) (j : J) (n : ℕ) :
    along p (shift i none) * strand c i j n = jumpMap c i (some j) n := by
  apply eq_points
  intro x
  have he : shift i none (hop i (some j) (p^n-1) x) = slide (p^n) i (some j) x := by
    have hp := pow_pos (Fact.out : p.Prime).pos n
    ext u
    · by_cases hu : u = i <;> simp [shift,hop,raiseX,slide,hu] <;> omega
    by_cases hu : u = j <;> simp [shift,hop,raiseX,slide,hu] <;> omega
  simp only [ContinuousLinearMap.mul_apply,strand,jumpMap,ContinuousLinearMap.smul_apply,
    along_basis,map_smul,along_slide,he]

lemma strand_summable (c : B → Option J → Bar p) (i : B) (j : J) :
    Summable (strand c i j) :=
  (summable_nat_add_iff 1).mp (pulseMap_summable c i (some j))

lemma strand_zero (c : B → Option J → Bar p) (i : B) (j : J) :
    strand c i j 0 = teichLift p (c i (some j)) • along p (raiseX (some j)) := by
  have he : (hop i (some j) 0 : Index B J → Index B J) = raiseX (some j) := by
    funext x; rw [hop,slide_zero]
  rw [strand,pow_zero,pow_one,jump_zero,one_mul,Nat.sub_self,he]

def strandSum (c : B → Option J → Bar p) (i : B) (j : J) : Op p (Index B J) :=
  ∑' n, strand c i j n

lemma strandSum_near (c : B → Option J → Bar p) (i : B) (j : J) :
    Near (strandSum c i j) (strand c i j 0) := by
  rw [Near,strandSum,(strand_summable c i j).tsum_eq_zero_add,add_sub_cancel_left]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (rate_pos p).le
  exact fun r => (pulseMap_norm c i (some j) r).trans
    (pow_le_of_le_one (rate_pos p).le (rate_lt_one p).le (Nat.succ_ne_zero _))

lemma strandSum_flux (c : B → Option J → Bar p) (i : B) (j : J) :
    along p (shift i none) * strandSum c i j = flux c i (some j) := by
  rw [strandSum,← (strand_summable c i j).tsum_mul_left]
  exact tsum_congr (strand_jump c i j)

lemma strandSum_comm (c : B → Option J → Bar p) (i l : B) (j k : J) :
    Commute (strandSum c i j) (strandSum c l k) := by
  apply Commute.tsum_left
  intro n
  apply Commute.tsum_right
  intro m
  unfold strand
  apply Commute.smul_left
  apply Commute.smul_right
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,along_basis]
  exact congrArg (basis p) (hop_comm _ _ _ _ _ _ _)

lemma strandSum_deg (h : j ≠ k) :
    Commute (xdeg p B j) (strandSum c i k) := by
  apply Commute.tsum_right
  intro n
  apply Commute.smul_right
  apply eq_points
  intro x
  have he : (hop i (some k) (p^n-1) x).2 j = x.2 j := by simp [hop,raiseX,slide,h]
  simp only [xdeg,ContinuousLinearMap.mul_apply,along_basis,diagonal_basis,he,map_smul]

lemma strandSum_tilt (c : B → Option J → Bar p) (i : B) (j : J) (M : Finset B) :
    Tilt (height M) (height M) 0 (strandSum c i j) := by
  refine Tilt.tsum _ (strand_summable c i j) fun n => ?_
  refine tilt_monomial (hop i (some j) (p^n-1))
    (fun _ => jump p n * teichLift p (c i (some j)) ^ p^n) ?_ ?_
  · intro x
    rw [strand,ContinuousLinearMap.smul_apply,along_basis]
  intro x
  rw [norm_mul,norm_pow]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (norm_teichLift_le_one _))).trans ((jump_bound p n).trans ?_)
  rw [height,height,mass_hop]
  exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)

lemma strandSum_live (c : B → Option J → Bar p) (i : B) (j : J)
    {x : Space p (Index B J)} (hx : Live (valid (t+1) M) x) :
    Live (valid t M) (strandSum c i j x) := by
  refine maps_live ?_ x hx
  intro z hz y hy
  let L := (WeightedC0.coordCLM y).comp
    (ContinuousLinearMap.apply ℂ_[p] (Space p (Index B J)) (basis p z))
  change L (∑' r, strand c i j r) = 0
  rw [L.map_tsum (strand_summable c i j)]
  refine (tsum_congr (g:=fun _ : ℕ => (0:ℂ_[p])) ?_).trans tsum_zero
  intro r
  change strand c i j r (basis p z) y = 0
  have hh : valid t M (hop i (some j) (p^r-1) z) :=
    (valid_slide hz i (some j) _).raised (some j)
  rw [strand,ContinuousLinearMap.smul_apply,along_basis,WeightedC0.smul_apply,
    show basis p _ y = 0 from live_basis p hh y hy,mul_zero]


namespace Alternating
variable [DecidableEq B]
variable {c : B → Option (Option B) → Bar p}
variable (π : Perm (Option B))

def rows (c : B → Option (Option B) → Bar p) (π : Perm (Option B)) : List B → Op p (Index B (Option B))
  | [] => 1
  | l::u => strandSum c l (π (some l)) * rows c π u

lemma rows_deg (c : B → Option (Option B) → Bar p) (u : List B) :
    Commute (xdeg p B (π none)) (rows c π u) := by
  induction u with
  | nil => rw [rows]; exact Commute.one_right _
  | cons l u ih =>
    rw [rows]
    exact (strandSum_deg (π.injective.ne (by simp))).mul_right ih

lemma rows_tilt (c : B → Option (Option B) → Bar p) (u : List B) :
    Tilt (height ∅) (height ∅) 0 (rows c π u) := by
  induction u with
  | nil => rw [rows]; exact Tilt.one _ _
  | cons l u ih =>
    rw [rows]
    exact (strandSum_tilt _ _ _ _).mul ih

lemma rows_live (c : B → Option (Option B) → Bar p) (u : List B)
    {x : Space p (Index B (Option B))} (hx : Live (valid (t+u.length) ∅) x) :
    Live (valid t ∅) (rows c π u x) := by
  induction u generalizing t with
  | nil => rw [rows,one_apply_eq_self];exact hx
  | cons l u ih =>
    rw [rows,ContinuousLinearMap.mul_apply]
    apply strandSum_live
    apply ih
    rwa [List.length_cons,← Nat.add_assoc,Nat.add_right_comm] at hx

def flip (π : Perm (Option B)) (i : B) := π * swap none (some i)

lemma untouched (i l : B) (h : l ≠ i) : flip π i (some l) = π (some l) := by
  simp [flip,swap_apply_def,h]

lemma rows_skip (c : B → Option (Option B) → Bar p) (i : B) (u : List B) (hi : i ∉ u) :
    rows c (flip π i) u = rows c π u := by
  induction u with
  | nil => rfl
  | cons l u ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [rows,rows,untouched π i l (Ne.symm hi.1),ih hi.2]

lemma rows_exchange (c : B → Option (Option B) → Bar p) (i : B) (u : List B)
    (hu : u.Nodup) (hi : i ∈ u) :
    strandSum c i (flip π i none) * rows c (flip π i) u =
    strandSum c i (π none) * rows c π u := by
  induction u with
  | nil => simp at hi
  | cons l u ih =>
    rw [List.nodup_cons] at hu
    rw [rows,rows]
    by_cases h : l = i
    · subst l
      rw [rows_skip π c i u hu.1]
      simp only [flip,Perm.mul_apply,swap_apply_left,swap_apply_right]
      rw [← mul_assoc,← mul_assoc,(strandSum_comm c i i _ _).eq]
    rw [untouched π i l h,← mul_assoc,← mul_assoc,(strandSum_comm c i l _ _).eq,
      (strandSum_comm c i l (π none) _).eq,mul_assoc,mul_assoc,
      ih hu.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm h))]

lemma flux_exchange (c : B → Option (Option B) → Bar p) (i : B) :
    flux c i (some (flip π i none)) * rows c (flip π i) univ.toList =
    flux c i (some (π none)) * rows c π univ.toList := by
  rw [← strandSum_flux,← strandSum_flux,mul_assoc,mul_assoc,
    rows_exchange π c i _ (nodup_toList _) (by simp)]

def parity (p : ℕ) [Fact p.Prime] (π : Perm (Option B)) : ℂ_[p] :=
  ((Perm.sign π : ℤ) : ℂ_[p])

lemma parity_norm (p : ℕ) [Fact p.Prime] : ‖parity p π‖ ≤ 1 :=
  IsUltrametricDist.norm_intCast_le_one _ _

lemma parity_flip (p : ℕ) [Fact p.Prime] (i : B) :
    parity p (flip π i) = -parity p π := by
  simp [parity,flip,Perm.sign_swap (show none ≠ some i by simp)]

lemma alternating_zero (c : B → Option (Option B) → Bar p) (i : B)
    (x : Space p (Index B (Option B))) :
    ∑ σ : Perm (Option B), parity p σ •
      flux c i (some (σ none)) (rows c σ univ.toList x) = 0 := by
  apply sum_ninvolution (fun σ => flip σ i)
  · intro σ
    have he := DFunLike.congr_fun (flux_exchange σ c i) x
    simp only [ContinuousLinearMap.mul_apply] at he
    rw [parity_flip,he,neg_smul,add_neg_cancel]
  · intro σ _ h
    have he := DFunLike.congr_fun h none
    simp [flip] at he
  · exact fun _ => mem_univ _
  intro σ
  simp [flip,mul_assoc]

lemma sum_dx (c : B → Option (Option B) → Bar p) {x : Space p (Index B (Option B))}
    (hx : ∀ j, xdeg p B j x = 0) :
    ∑ σ : Perm (Option B), parity p σ • Dx c (σ none) (rows c σ univ.toList x) = 0 := by
  have he (σ : Perm (Option B)) :
      Dx c (σ none) (rows c σ univ.toList x) =
      ∑ i, flux c i (some (σ none)) (rows c σ univ.toList x) := by
    have hg := DFunLike.congr_fun (rows_deg σ c univ.toList).eq x
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hx,map_zero] at hg
    rw [Dx,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply]
    exact (congrArg (· + _) hg).trans (zero_add _)
  simp only [he,Finset.smul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => alternating_zero c i x


open Fiber.Row
open Rank.Line (usable indexWeight)
open Float (Chart rawSpace quotient)
variable {F : Rank.Chart.Frame B (padicValSubring p)}
variable (S : Switch c) (C : Chart F c)

lemma base_live (B : Type) [Fintype B] : usable (Fintype.card B) ((0,0) : Rank.Line.Index B) := by
  simp [usable]

def start : rawSpace p B := Float.incl C (Fintype.card B) (basis p (0,0))

lemma valid_start : Live (valid (Fintype.card B) ∅) (start C) := Float.included C _ _

lemma norm_start : ‖start C‖ ≤ 1 := by
  refine ((Float.incl C _).le_opNorm _).trans (mul_le_one₀ (Switch.incl_tilt C _).norm
    (norm_nonneg _) ?_)
  exact (Rank.Tate.basis_norm _).le

lemma start_deg (j : Option B) : xdeg p B j (start C) = 0 := by
  have h : Live (fun x : Key B => x.2 j = 0) (start C) := by
    intro x hx
    have hl := Float.lift_unit C _ _ (base_live B)
    have he : ¬ (valid (Fintype.card B) ∅ x ∧ height ∅ x ≤ indexWeight ((0,0) : Rank.Line.Index B)) := by
      rintro ⟨ha,hb⟩
      have hf := ha.2
      have hm : x.2 j ≤ degX x := single_le_sum (f:=x.2) (fun _ _ => Nat.zero_le _) (mem_univ _)
      simp only [height,card_empty,indexWeight,map_zero] at hb
      exact hx (by omega)
    change Float.incl C _ (Rank.Tate.basis p (0,0)) x = 0
    rw [Float.incl,ContinuousLinearMap.comp_apply,(live_basis p (base_live B)).fixed,
      Rank.Tate.extend_basis,Rank.Tate.include_apply]
    exact congrArg (fun a : padicValSubring p => (a : ℂ_[p])) (piece_zero hl _ he)
  refine on_live (F:=xdeg p B j) (G:=0) ?_ _ h
  intro x hx
  rw [show Rank.Tate.basis p x = basis p x from rfl,xdeg,diagonal_basis,
    show x.2 j = 0 from hx,Nat.cast_zero,zero_smul,ContinuousLinearMap.zero_apply]

def face (π : Perm (Option B)) : quotient p B :=
  S.project C 0 (rows c π univ.toList (start C))

lemma face_live : Live (usable 0) (face S C π) := S.projected C _ _

lemma face_paid (y : Rank.Line.Index B) : ‖face S C π y‖ ≤ rate p ^ indexWeight y := by
  have he := (S.project_tilt C 0).after ((rows_tilt π c univ.toList).after
    (Switch.incl_tilt C (Fintype.card B)))
  have hh := he (0,0) y
  simp only [indexWeight,map_zero,zero_add,Nat.sub_zero] at hh
  exact hh

lemma row_valid :
    Live (valid 0 ∅) (rows c π univ.toList (start C)) := by
  apply rows_live
  simpa using valid_start C

lemma face_dx :
    ∑ π : Perm (Option B), parity p π • S.column C 0 (π none) (face S C π) = 0 := by
  have he := congrArg (S.project C 0) (sum_dx c (start_deg C))
  rw [map_sum,map_zero] at he
  refine Eq.trans (sum_congr rfl fun σ _ => ?_) he
  rw [map_smul,face,S.column_apply C (row_valid σ C)]

def signed (j : Option B) : quotient p B :=
  ∑ σ : Perm B, let π := Perm.decomposeOption.symm (j,σ)
                parity p π • face S C π

lemma signed_dx : ∑ j, S.column C 0 j (signed S C j) = 0 := by
  have he := face_dx S C
  rw [← Equiv.sum_comp Perm.decomposeOption.symm,Fintype.sum_prod_type] at he
  refine Eq.trans (sum_congr rfl fun j _ => ?_) he
  rw [signed,map_sum]
  refine sum_congr rfl fun σ _ => ?_
  have h : Perm.decomposeOption.symm (j,σ) none = j := by simp
  simp only [h,map_smul]

lemma signed_live (j : Option B) : Live (usable 0) (signed S C j) := by
  intro y hy
  rw [signed,WeightedC0.sum_apply]
  apply sum_eq_zero
  intro σ _
  simp only [WeightedC0.smul_apply,face_live _ _ _ y hy,mul_zero]

lemma signed_paid (j : Option B) (y : Rank.Line.Index B) :
    ‖signed S C j y‖ ≤ rate p ^ indexWeight y := by
  rw [signed,WeightedC0.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (rate_pos p).le _)
    fun σ _ => ?_
  rw [WeightedC0.smul_apply,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (parity_norm _ p)).trans (face_paid _ _ _ _)


def heads (c : Coeff B (Bar p)) (π : Perm (Option B)) : List B → Op p (Key B)
  | [] => 1
  | i::u => strand c i (π (some i)) 0 * heads c π u

lemma strand_zero_norm (c : Coeff B (Bar p)) (i : B) (j : Option B) : ‖strand c i j 0‖ ≤ 1 := by
  rw [strand_zero,norm_smul]
  exact mul_le_one₀ (norm_teichLift_le_one _) (norm_nonneg _) (along_le _ _)

lemma rows_near (c : Coeff B (Bar p)) (u : List B) : Near (rows c π u) (heads c π u) := by
  induction u with
  | nil => exact Near.refl _
  | cons i u ih =>
    rw [rows,heads]
    exact (strandSum_near c i _).comp ih (strand_zero_norm _ _ _) (rows_tilt _ _ _).norm

lemma face_near :
    ‖face S C π - Float.proj C 0 (heads c π univ.toList (start C))‖ ≤ rate p :=
  by
    have hn := (S.project_near C 0).comp (rows_near π c univ.toList) (Switch.proj_tilt C 0).norm
      (rows_tilt π c univ.toList).norm
    exact hn.apply (norm_start C)

lemma heads_live (c : Coeff B (Bar p)) (u : List B)
    {x : rawSpace p B} (hx : Live (valid (t+u.length) ∅) x) :
    Live (valid t ∅) (heads c π u x) := by
  induction u generalizing t with
  | nil => rw [heads,one_apply_eq_self];exact hx
  | cons l u ih =>
    rw [heads,ContinuousLinearMap.mul_apply,strand_zero,ContinuousLinearMap.smul_apply]
    intro y hy
    rw [WeightedC0.smul_apply]
    refine mul_eq_zero_of_right _ (Float.times_live (t:=t) _ _ (ih ?_) y hy)
    rwa [List.length_cons,← Nat.add_assoc,Nat.add_right_comm] at hx

section
open Polynomial
open Rank.Line (pack pack_term atom operator_atom timesX down)
variable {R : Type} [CommRing R]

def poly (a : B → R) : Option B → R[X]
  | none => Polynomial.X
  | some i => Polynomial.X - Polynomial.C (a i)

def scale (G : Rank.Chart.Frame B R) : Option B → R
  | none => 1
  | some i => G.s i

lemma line_pack (G : Rank.Chart.Frame B R) (j : Option B) (P : R[X]) :
    lineMult G (some j) (pack 0 P) = scale G j • pack 0 (poly G.a j * P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    rw [map_add,map_add,ih,jh,mul_add,map_add,smul_add]
  | monomial k r =>
    cases j with
    | none =>
      rw [pack_term,map_smul,lineMult,timesX,operator_atom,scale,poly,X_mul_monomial,pack_term,one_smul]
    | some j =>
      rw [pack_term,map_smul,lineMult,LinearMap.smul_apply,LinearMap.sub_apply,
        LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,down,timesX,operator_atom,
        operator_atom,scale,poly,sub_mul,X_mul_monomial,← Polynomial.smul_eq_C_mul,map_sub,map_smul,
        pack_term,pack_term,Finsupp.zero_apply,Nat.cast_zero,mul_zero,neg_zero,zero_smul,zero_add]
      module

lemma pack_one (B : Type) (R : Type) [CommRing R] :
    pack (0:B →₀ ℕ) (1:R[X]) = Rank.Line.atom R 0 0 := by
  simpa only [monomial_zero_left,C_1,one_smul] using pack_term (0:B →₀ ℕ) 0 (1:R)

def units (F : Rank.Chart.Frame B (padicValSubring p)) (c : Coeff B (Bar p))
    (i : B) (j : Option B) : padicValSubring p := Float.liftCoeff c i (some j) * scale F j

lemma head_formula (u : List B) (hu : u.Nodup) (ht : t + u.length = Fintype.card B) :
    Float.proj C t (heads c π u (start C)) =
    Rank.Tate.includeFinite ((∏ i ∈ u.toFinset, units F c i (π (some i))) •
      pack 0 (∏ i ∈ u.toFinset, poly F.a (π (some i)))) := by
  induction u generalizing t with
  | nil =>
    simp only [List.length_nil,add_zero] at ht
    subst t
    rw [heads,one_apply_eq_self,start, show basis p ((0,0) : Rank.Line.Index B) = Rank.Tate.basis p (0,0) from rfl,Float.project_included C _ (live_basis _ (base_live B)),
      List.toFinset_nil,prod_empty,prod_empty,one_smul,pack_one]
    exact (Rank.Tate.include_single _).symm
  | cons i u ih =>
    rw [List.nodup_cons] at hu
    have ht' : t+1+u.length = Fintype.card B := by simp only [List.length_cons] at ht;omega
    have hv : Live (valid (t+1) ∅) (heads c π u (start C)) :=
      heads_live π c u (by rw [ht'];exact valid_start C)
    have hi : i ∉ u.toFinset := by simpa using hu.1
    rw [heads,ContinuousLinearMap.mul_apply,strand_zero,ContinuousLinearMap.smul_apply,map_smul,
      Float.project_times C hv,ih hu.2 ht',Rank.Tate.extend_apply,map_smul,line_pack,
      List.toFinset_cons,prod_insert hi,prod_insert hi,Rank.Tate.include_smul,
      Rank.Tate.include_smul,Rank.Tate.include_smul]
    simp only [units,Subring.coe_mul,Float.liftCoeff,smul_smul]
    congr 1
    ring
end


def full (F : Rank.Chart.Frame B (padicValSubring p)) : Matrix B B (padicValSubring p) :=
  Matrix.of fun i k => F.P k i

def dual (F : Rank.Chart.Frame B (padicValSubring p)) : Matrix B B (padicValSubring p) :=
  Matrix.of fun i k => F.Q k i

lemma dual_full (F : Rank.Chart.Frame B (padicValSubring p)) :
    (dual F).det * (full F).det = 1 := by
  have he : dual F * full F = 1 := by
    ext i k
    simp only [Matrix.mul_apply,dual,full,Matrix.of_apply,Matrix.one_apply]
    simp_rw [mul_comm (F.Q _ i)]
    rw [F.pq]
    by_cases h : i = k <;> simp [h,Ne.symm,eq_comm]
  rw [← Matrix.det_mul,he,Matrix.det_one]

def coeffMatrix (F : Rank.Chart.Frame B (padicValSubring p)) (c : Coeff B (Bar p)) (j : Option B) :
    Matrix B B (padicValSubring p) :=
  Matrix.of fun i k => units F c k (swap none j (some i))

lemma units_pivot (h : matchesFrame F (Float.liftCoeff c)) (k i : B) :
    units F c k (some i) = F.P k i := by
  rw [units,scale,← h.1 k i,mul_assoc,Units.inv_mul,mul_one]

lemma units_last (h : matchesFrame F (Float.liftCoeff c)) (k : B) :
    units F c k none = -(∑ i, F.P k i) := by
  rw [units,scale,← h.2.1 k,mul_one]

lemma matrix_none (h : matchesFrame F (Float.liftCoeff c)) : coeffMatrix F c none = full F := by
  ext i k
  simp only [coeffMatrix,Matrix.of_apply,swap_self,Equiv.refl_apply,units_pivot h,full]

lemma matrix_pivot (h : matchesFrame F (Float.liftCoeff c)) (j : B) :
    coeffMatrix F c (some j) =
    (full F).updateRow j (∑ k, (-1:padicValSubring p) • full F k) := by
  ext i k
  by_cases hi : i = j
  · subst i
    rw [Matrix.updateRow_self,coeffMatrix,Matrix.of_apply,swap_apply_right,units_last h]
    simp [Finset.sum_apply,full]
  rw [Matrix.updateRow_ne hi,coeffMatrix,Matrix.of_apply,
    swap_apply_of_ne_of_ne (by simp) (by simpa using hi),units_pivot h]
  rfl

lemma matrix_pivot_det (h : matchesFrame F (Float.liftCoeff c)) (j : B) :
    (coeffMatrix F c (some j)).det = -(full F).det := by
  rw [matrix_pivot h,Matrix.det_updateRow_sum _ _ (fun _ => (-1:padicValSubring p)),
    neg_one_smul]

lemma reindex (j : Option B) (σ : Perm B) (i : B) :
    Perm.decomposeOption.symm (j,σ) (some i) = swap none j (some (σ i)) := rfl

lemma poly_prod (j : Option B) (σ : Perm B) (F : Rank.Chart.Frame B (padicValSubring p)) :
    ∏ i, poly F.a (Perm.decomposeOption.symm (j,σ) (some i)) = Rank.Line.coordinate F.a j := by
  simp only [reindex]
  rw [Equiv.prod_comp σ (fun i => poly F.a (swap none j (some i)))]
  cases j with
  | none => simp [Rank.Line.coordinate,Rank.Line.root,poly]
  | some j =>
    rw [← mul_prod_erase _ _ (mem_univ j),swap_apply_right,Rank.Line.coordinate,Rank.Line.minor,poly]
    apply congrArg (_ * ·)
    refine prod_congr (by ext; simp) ?_
    intro i hi
    have hn : i ≠ j := by simpa using hi
    rw [swap_apply_of_ne_of_ne (by simp) (by simpa using hn),poly]

lemma parity_decomp (p : ℕ) [Fact p.Prime] (j : Option B) (σ : Perm B) :
    parity p (Perm.decomposeOption.symm (j,σ)) =
    parity p (swap none j) * ((Perm.sign σ : ℤ) : ℂ_[p]) := by
  change parity p (swap none j * σ.optionCongr) = _
  simp [parity,optionCongr_sign]
  split <;> simp

lemma det_coefficient (h : matchesFrame F (Float.liftCoeff c)) (j : Option B) :
    (∑ σ : Perm B, parity p (Perm.decomposeOption.symm (j,σ)) *
      ((∏ i, units F c i (Perm.decomposeOption.symm (j,σ) (some i)) : padicValSubring p) : ℂ_[p])) =
      ((full F).det : ℂ_[p]) := by
  have he : parity p (swap none j) * ((coeffMatrix F c j).det : ℂ_[p]) =
      ((full F).det : ℂ_[p]) := by
    cases j with
    | none => simp [parity,matrix_none h]
    | some j => simp [parity,Perm.sign_swap (show none ≠ some j by simp),matrix_pivot_det h]
  refine Eq.trans ?_ he
  change _ = _ * (padicValSubring p).subtype (coeffMatrix F c j).det
  rw [Matrix.det_apply',map_sum,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [parity_decomp,mul_assoc,map_mul,map_intCast,reindex,coeffMatrix,Matrix.of_apply]
  rfl


open Rank.Lift (zeroLayer)
open Rank.Line (Nodes pack coordinate)

lemma zero_aug (hn : Nodes F.a) (hb : 1 ≤ Fintype.card B) (j : Option B) :
    aug (zeroLayer F.a hn hb) (varPt p j 0) = Rank.Tate.includeFinite (pack 0 (coordinate F.a j)) := by
  change Rank.Tate.extend (Rank.Line.colAug F.a 1) (Rank.Tate.basis p (j,0)) = _
  rw [Rank.Tate.extend_basis]
  change Rank.Tate.includeFinite (Rank.Line.colAug F.a 1 (Rank.Tate.unitVec _ (j,0))) = _
  rw [Rank.Line.colAug,LinearMap.comp_apply,Rank.Line.change_unit,Rank.Line.evaluate_pack,
    Rank.Line.power_zero,Module.End.one_apply]

def lead (π : Perm (Option B)) := Float.proj C 0 (heads c π univ.toList (start C))

lemma lead_val (j : Option B) (σ : Perm B) :
    lead C (Perm.decomposeOption.symm (j,σ)) =
    ((∏ i, units F c i (Perm.decomposeOption.symm (j,σ) (some i)) : padicValSubring p) : ℂ_[p]) •
    Rank.Tate.includeFinite (pack 0 (coordinate F.a j)) := by
  rw [lead,head_formula _ C _ (nodup_toList _) (by simp),toList_toFinset,poly_prod,
    Rank.Tate.include_smul]

lemma lead_sum (h : matchesFrame F (Float.liftCoeff c)) (j : Option B) :
    (∑ σ : Perm B, parity p (Perm.decomposeOption.symm (j,σ)) •
      lead C (Perm.decomposeOption.symm (j,σ))) =
    ((full F).det : ℂ_[p]) • Rank.Tate.includeFinite (pack 0 (coordinate F.a j)) := by
  simp only [lead_val,smul_smul,← Finset.sum_smul,det_coefficient h j]

lemma signed_near (h : matchesFrame F (Float.liftCoeff c)) (j : Option B) :
    ‖signed S C j - ((full F).det : ℂ_[p]) •
      Rank.Tate.includeFinite (pack 0 (coordinate F.a j))‖ ≤ rate p := by
  rw [← lead_sum C h j,signed,← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rate_pos p).le fun σ _ => ?_
  rw [← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (parity_norm _ p)).trans (face_near _ S C)

def normalize (F : Rank.Chart.Frame B (padicValSubring p)) : ℂ_[p] := (dual F).det

lemma normalize_le (F : Rank.Chart.Frame B (padicValSubring p)) : ‖normalize F‖ ≤ 1 :=
  (dual F).det.property

lemma normalized (h : matchesFrame F (Float.liftCoeff c)) (j : Option B) :
    ‖normalize F • signed S C j -
      Rank.Tate.includeFinite (pack 0 (coordinate F.a j))‖ ≤ rate p := by
  have he : normalize F * ((full F).det : ℂ_[p]) = 1 := by
    rw [normalize,← Subring.coe_mul,dual_full];rfl
  have hn := mul_le_of_le_one_left (norm_nonneg _) (normalize_le F)
    |>.trans (signed_near S C h j)
  rwa [← norm_smul,smul_sub,smul_smul,he,one_smul] at hn

def zeroSeeds (hn : Nodes F.a) (hb : 1 ≤ Fintype.card B) (h : matchesFrame F (Float.liftCoeff c)) :
    Seeds (zeroLayer F.a hn hb) where
  value j := normalize F • signed S C j
  live j y hy := by
    rw [WeightedC0.smul_apply,signed_live S C j y hy,mul_zero]
  paid j y := by
    rw [WeightedC0.smul_apply,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (normalize_le F)).trans (signed_paid S C j y)
  near j := by rw [zero_aug];exact normalized S C h j

theorem solve_zero (hn : Nodes F.a) (hb : 1 ≤ Fintype.card B)
    (h : matchesFrame F (Float.liftCoeff c)) : Nonempty (S.Coord C 0) := by
  apply S.coord_zero C hn hb (zeroSeeds S C hn hb h)
  change ∑ j, S.column C 0 j (normalize F • signed S C j) = 0
  simp only [map_smul,← Finset.smul_sum,signed_dx,smul_zero]

theorem solve (hn : Nodes F.a) (hb : 1 ≤ Fintype.card B)
    (h : matchesFrame F (Float.liftCoeff c)) (ht : t ≤ Fintype.card B + 1) :
    Nonempty (S.Coord C t) := by
  cases t with
  | zero => exact solve_zero S C hn hb h
  | succ t =>
    obtain ⟨V,_,hv⟩ := exists_subset_card_eq (s:=(univ : Finset B))
      (show t ≤ (univ : Finset B).card by rw [card_univ];omega)
    exact S.coord_free C hn V (t+1) hb ht (by omega) hv

end Alternating
end GpFruit.Raw.Canonical

